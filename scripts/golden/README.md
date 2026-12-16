# Golden-output comparison

`golden.mjs` runs the CLI on every example file in the repository root, in several modes, and
compares the outputs of two revisions. It answers "did this change alter anything the CLI prints
or saves, and what exactly?". Use it before committing a refactor, which should come out
identical, or a fix, where every difference should be one you can explain.

It complements `npm test` and doesn't replace it. It takes a few minutes, drives the REPL by
timing, and its verdict needs a person to read the diff. It is not run by `npm test`.

## Usage

Run it with Node from the repository root. On a WSL checkout that shares `node_modules` with
Windows, run it on the Windows side (see `CLAUDE.md`), e.g.
`cmd.exe /c "cd /d C:\Projects\ReteReasoner && node scripts\golden\golden.mjs"`.

```bash
node scripts/golden/golden.mjs                  # HEAD vs the working tree (uncommitted changes)
node scripts/golden/golden.mjs <base> [<head>]  # two revisions; head defaults to the working tree
node scripts/golden/golden.mjs capture <dir>    # just capture the working tree's outputs
```

Exit status: `0` identical, `1` differences (a unified diff is printed), `2` error, including
the REPL driver losing input. In that case the two captures aren't comparable, so rerun.

A revision other than the working tree is checked out into a temporary `git worktree` that
links to this checkout's `node_modules`, and is removed afterwards. The outputs are kept in
`<tmpdir>/rete-reasoner-golden/base-<rev>` and `head-<rev>` for closer reading.

## What is captured

For each example file (`test.rete`, `test2.rete`, `test2-fail.rete`, `test-fuzzy.rete`,
`agent-world.rete`, `schema-fail.rete`):

- **batch modes:** `plain`, `trace` (`-t`), `strat` (`-s strat`), `reactive` (`-r`),
  `schemaflag` (`-c`) and `badstrat` (an unknown strategy), each from a clean start (`-l`);
- **`interactive`:** a list of REPL commands per example (help, explain, retract, run, a parse
  error, an empty line), from a clean start;
- **`reload`:** the same commands again, on the session the interactive run saved.

Each case gives `<example>.<mode>.out` (stdout, plus the exit code), `.err` (stderr) and `.json`
(the saved session, pretty-printed). The command lists and modes are at the top of
`golden.mjs`; extend them when you add an example file or a CLI feature.

## Normalisation

- **Removed:** ANSI escape codes, stack frames, and the source excerpt Node prints under a crash's
  `file:line` header (they change with any edit to the source).
- **Replaced:** source locations become `<SRC>`, and the temporary work directory becomes `<WORK>`.
- **REPL echo:** inquirer redraws the prompt on every keystroke, so a typed line becomes one
  `> <line>` line.

Everything else, including warnings, trace output and the session JSON, is compared as it is.
