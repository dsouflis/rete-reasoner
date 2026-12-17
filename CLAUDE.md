# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

ReteReasoner is a TypeScript forward-chaining production-rule reasoner, usable as a CLI
(`src/index.ts`) or as a library (`src/reasoner.ts`'s `Reasoner` class), built on top of
[rete-next](https://github.com/dsouflis/rete-next), a sibling project — `node_modules/rete-next`
is symlinked to `../rete-next`. It reads a `.rete` production file, builds or loads a Rete network,
runs it to a fixed point (or `MAX_CYCLES`), and optionally drops into an interactive REPL.

`README.md` already documents the domain/user-facing side in depth (CLI usage, interactive
commands, conflict resolution strategies, schema checking, fuzzy inference, session persistence) —
this file covers architecture and dev workflow instead of duplicating that.

## Commands

```bash
npm run dev -- -f <file.rete> [options]   # tsx --env-file=.env src/index.ts — run the CLI from TS source
npm run lint                               # eslint . (no eslint config file currently present in the repo)
npm test                                   # mocha, spec/**/*.spec.ts (unit + end-to-end TMS tests, fixtures in spec/fixtures/)
npx tsc --noEmit                           # type-check only; there's no `compile`/`build` script
node scripts/golden/golden.mjs [base] [head]  # CLI golden-output diff between revisions (default HEAD vs working tree)
```

`-f`/`--file` (the default positional option) is required — running without it just prints the
usage banner and exits. `npm run dev` loads `.env` (`--env-file=.env`); `OPENAI_API_KEY` needs to be
set there for the interactive chatbot query flow (`interactiveChat`), but everything else works
without it.

There's no wired-up build step for normal use: `package.json`'s `main`/`types` point at `dist/`, but
`npm run dev` runs `src/index.ts` directly via `tsx`, and nothing runs `tsc` as part of the usual
workflow.

**Known environment quirk** (same root cause as in `rete-next`): in a WSL checkout that shares
`node_modules` with a Windows checkout of this repo, `tsx`'s bundled `esbuild` binary can be built
for the wrong platform (`@esbuild/win32-x64` present, `linux-x64` needed), and `npm run dev`/
`npm test` fail with a platform-mismatch error that has nothing to do with any code change.
Reinstalling `node_modules` from WSL would fix it locally but risks breaking the Windows-side
checkout that shares the same directory — verify those two commands from the Windows side instead.
From WSL that works directly through interop: `cmd.exe /c "cd /d C:\Projects\ReteReasoner && npm test"`.
`npx tsc --noEmit` works fine from either side, since it doesn't go through `tsx`/`esbuild`.

## Architecture

### Dependency on rete-next

Everything Rete-related — `Rete`, `Condition`/`GenericCondition`/`NegativeCondition`/
`PositiveCondition`/`AggregateCondition`, `Token`, `WME`/`FuzzyWME`, `ProductionNode`, the
condition-tree (de)serializer (`serializeCondition`/`deserializeCondition`), `evalVariablesInToken`
— comes from `rete-next/index`; the `.rete`-file grammar/parser (`parseRete`) comes from
`rete-next/productions0`. Since `rete-next`'s `package.json` has no `"exports"` map, these subpath
imports resolve straight to `rete-next`'s `.ts` source (via `tsx`'s loader, or TypeScript's own
resolution for `tsc`) — not to a `dist/` build. Changes made directly in `../rete-next/index.ts` are
picked up immediately here, no build step needed there.

### Source layout

- `src/reasoner.ts` — the `Reasoner` class: the whole reasoning core, with no I/O of its own.
  Constructed with `ReasonerOptions` (`strategy` — a built-in name/prefix or a custom
  `{name, fnc}`; `schemaCheck`, `reactive`, `trace`; `logger`, default `console`; `onParseError`,
  default throw). All messages go through the logger; files and session snapshots are the caller's.
  Main methods: `load(text)`, `loadAndRun(text)`, `run()`, `runQueries()`, `runDefuzzification()`,
  `retract(id, attr, val)`, `explain(wme)`, `showKnowledgeBase()`, `schemaDescription()`,
  `exportSession()`/`importSession()`.
- `src/index.ts` — the CLI only: argument parsing, reading the `.rete` file, saving/loading
  `<basename>.json`, the REPL and the OpenAI chat. It wires the logger to `console` and
  `onParseError` to print-and-`process.exit()`, so CLI behaviour is unchanged from the
  single-file version (verified against golden outputs of every example file).
- `src/tms.ts` — pure TMS helpers (unit-tested without the CLI).
- `src/fuzzy.ts` — sigmoid membership functions, `DeclaredFuzzyVariable`, the two fuzzy systems.

### Reasoner state

The `Reasoner` instance holds what used to be module-level globals:

- `rete: Rete` — the live matcher instance.
- `productions: ProductionSpec[]` — `{production: ProductionNode, rhsAssert?: GenericCondition[]}`.
  `rete-next` itself has no notion of an RHS *action*; `rhsAssert` (the facts to add when a
  production fires) is entirely this app's layer on top, tracked in parallel to `rete-next`'s own
  `ProductionNode`.
- `strata: ProductionSpec[][]` / `stratumBeingRead` — groups of productions separated by
  `#stratum` directives, used by the `stratifiedManual` conflict resolution strategy.
- `queries: Query[]`, `justifications: WMEJustification[]` — the query list, and the
  justification-based truth-maintenance structure (`ProductionJustification`/
  `DefuzzificationJustification`/`AxiomaticJustification`) that `retract`/`explain` operate on.
- `patternsForAttributes`, `schemaCheck` — the `#schema`/`#schemacheck` machinery.
- `fuzzySystem`, `fuzzyVariableKinds` — fuzzy inference config from `#fuzzy` directives
  (`DeclaredFuzzyVariable` implements rete-next's `FuzzyVariable`; `MinMaxFuzzySystem`/
  `MultiplicativeFuzzySystem` implement `FuzzySystem`).

### Parsing and execution

`Reasoner.load` (formerly `readInputInterpretDirectivesAndParseAndExecute`) walks the input file line by line, splitting off
`#`-prefixed directive lines (handled by `executeDirective`/`fuzzyDirectiveHandling`, which mutate
the module state above) from Rete syntax, which gets batched and handed to `parseAndExecute`
(parses via `parseRete`, then calls `rete.addProduction`/`rete.addWMEsFromConditions`/`rete.query`
per parsed spec). This path runs for a fresh start — no saved session, or `-l`/`--clean` passed.

### Run loop and conflict resolution

`run()` loops: compute the conflict set (`findConflictSet`), pick one candidate via the selected
`ConflictResolutionStrategy` (`firstMatch` / `stratifiedManual`, chosen by `-s`/`--strategy`, or
a custom one passed to the constructor; its function receives the conflict set and the reasoner), fire it (`willFire()` on the `ProductionNode`, then update `justifications` and
call `rete.addWMEsFromConditions` for its `rhsAssert`), repeat until no conflicts remain or
`MAX_CYCLES` is hit. `--reactive` switches to a TMS-free mode where RHS WMEs toggle (add/remove) on
repeated assertion instead of accumulating justifications.

One cycle is split into `startFiring` (pick, fire, withdraw lost support), `callAction` and `assertForToken`, so that
`runAsync()` can share it. **Production actions** (library only, no CLI syntax): `ReasonerOptions.actions` maps a
production's name to a function called once per new token with its bindings and WMEs. The triples it returns are
asserted with the production's `(! ...)` and get the same `{prod, token}` justification, so truth maintenance withdraws
them with the token. A production may have an action and no `(! ...)`. `run()`/`retract()` throw on an action that
returns a Promise; use `runAsync()`/`retractAsync()`. Actions are not saved in a session: re-register them by name
before `importSession`. Tests: `spec/reasoner.spec.ts` "production actions" with `spec/fixtures/action-rate.rete`.

### Session persistence (save/load)

Every run ends by writing the whole session to `<basename>.json` next to the input file
(`saveSession`) — `rete.exportNetwork()` (rete-next's network snapshot; see
`../rete-next/README-snapshot.md`) plus everything layered on top here (`justifications`,
`rhsAssert` per production, `queries`, `strata`, schema/fuzzy config). On startup, if that file
exists and `-l`/`--clean` wasn't passed, `loadSession` restores everything from it instead of
parsing the `.rete` file at all — `restoreNetwork` rebuilds the network structure and bulk-loads its
content without replaying any WMEs through the matcher. `WME`/`Token` references inside
`justifications` are re-resolved *by value* against the restored network
(`WME.toString()`/`Token.toArray()`), not through any rete-next-side index — that correlation logic
lives entirely in `Reasoner.serializeJustification`/`deserializeJustification`. See `README.md`'s
"Session Persistence" section for the user-facing behavior and the exact `-l`/`--clean` semantics,
and `TESTING-session-save-load.md` (untracked, local) for a manual test checklist. Save/load is
exercised end to end by `spec/reasoner.spec.ts`'s round-trip tests and the golden harness's
`reload` mode.

### Interactive mode

`interactive()` is a REPL (`@inquirer/prompts`) dispatching on `retract`/`explain`/`run`/`clear`/
`help`/`quit`|`exit`|`bye`, falling through to `interactiveChat` (OpenAI-backed natural-language
query support, gated on `OPENAI_API_KEY` and on the knowledge base's `#schema` documentation) for
anything else.

## Checking a change against the CLI's previous behaviour

`npm test` covers the reasoner's logic. For anything that may change what the CLI prints or saves
(a refactor, a fix in shared code), also run `scripts/golden/golden.mjs` (see its `README.md`): it
diffs every example file's stdout, stderr and session JSON across modes between two revisions. A
refactor should come out identical; for a fix, account for every difference before committing.
Exit status 2 with a "DRIVER:" message means the REPL driver lost input: rerun, don't read the diff.
