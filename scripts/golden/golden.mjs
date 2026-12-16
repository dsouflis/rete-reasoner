#!/usr/bin/env node
// Golden-output comparison for the ReteReasoner CLI. See README.md in this folder.
//
//   node scripts/golden/golden.mjs                  compare HEAD with the working tree
//   node scripts/golden/golden.mjs <base> [<head>]  compare two revisions (head: working tree if omitted)
//   node scripts/golden/golden.mjs capture <dir>    capture the working tree's outputs into <dir>
//
// Every example file runs through the CLI in several modes; stdout, stderr and the saved session
// are normalised (ANSI codes, temp paths, stack frames, REPL redraws) and written one file each.
// A revision other than the working tree is checked out into a temporary git worktree that shares
// this checkout's node_modules. Exit status: 0 identical, 1 differences, 2 error.
import {spawn, spawnSync} from 'child_process';
import {
  copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync,
} from 'fs';
import {tmpdir} from 'os';
import {basename, dirname, join, resolve} from 'path';
import {fileURLToPath} from 'url';

const repoRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..', '..');

// ------------------------------------------------------------------ what gets run

const examples = {
  // example file: REPL lines for the interactive and reload modes
  'test.rete': ['help', 'help retract', 'explain Adam husband Eve', 'retract Sarah mother Isaac',
    'retract Adam husband Eve', 'run (! (Sarah mother Isaac))', 'run (! (x y z)) )))', 'retract no such wme', ''],
  'test2.rete': ['explain robbin hunting-possible-by shooting', 'retract duck fly can',
    'run (! (robbin fly cannot))', 'retract robbin fly cannot'],
  'test2-fail.rete': ['retract dodo fly cannot'],
  'test-fuzzy.rete': ['explain joe tip 0', 'run (! (zzz food 3))'],
  'agent-world.rete': [],
  'schema-fail.rete': ['retract duck is-a bird'],
};
const batchModes = {
  plain: [],
  trace: ['-t'],
  strat: ['-t', '-s', 'strat'],
  reactive: ['-t', '-r'],
  schemaflag: ['-c'],
  badstrat: ['-s', 'zzz'],
};

// ------------------------------------------------------------------ driving the CLI

const stripAnsi = s => s.replace(/\x1b\[[0-9;?]*[A-Za-z]/g, '');

function runCli(tree, args, replLines) {
  return new Promise(resolvePromise => {
    const child = spawn(process.execPath, ['--import', 'tsx', join(tree, 'src', 'index.ts'), ...args], {cwd: tree});
    let out = '', err = '', last = Date.now();
    const problems = [];
    child.stdout.on('data', d => { out += d; last = Date.now(); });
    child.stderr.on('data', d => { err += d; last = Date.now(); });
    const closed = new Promise(r => child.on('close', code => r(code)));

    const sleep = ms => new Promise(r => setTimeout(r, ms));
    const clean = () => stripAnsi(out);
    // Waiting at a prompt: output quiet, and the last thing drawn is inquirer's fresh "? >" prompt.
    const atPrompt = () => Date.now() - last > 300 && /\? >\s*$/.test(clean());
    const echoes = () => (clean().match(/✔ >/g) || []).length;
    async function until(pred, ms) {
      const end = Date.now() + ms;
      while (Date.now() < end) {
        if (pred()) return true;
        if (child.exitCode !== null) return false;
        await sleep(50);
      }
      return false;
    }

    (async () => {
      if (!replLines) return;
      for (const line of [...replLines, 'quit']) {
        if (!await until(atPrompt, 20000)) {
          if (child.exitCode === null) problems.push(`no prompt before typing ${JSON.stringify(line)}`);
          break;
        }
        const before = echoes();
        let accepted = false;
        for (let attempt = 0; attempt < 3 && !accepted; attempt++) {
          child.stdin.write(line + '\n');
          last = Date.now();
          // inquirer echoes an accepted line as "✔ > line"; a line typed too early is lost silently.
          accepted = await until(() => echoes() > before || child.exitCode !== null, 3000);
        }
        if (!accepted) problems.push(`line not accepted: ${JSON.stringify(line)}`);
      }
    })();

    closed.then(code => resolvePromise({out: clean(), err: stripAnsi(err), code, problems}));
  });
}

/** Drops the source excerpt Node prints under a crash's "file:///...ts:LINE" header (up to the blank line). */
function dropSourceExcerpts(lines) {
  const kept = [];
  let skipping = false;
  for (const line of lines) {
    if (skipping) {
      if (line.trim() === '') skipping = false; else continue;
    }
    kept.push(line);
    if (line === '<SRC>') skipping = true;
  }
  return kept;
}

function normalise(text, workDir) {
  const lines = text
    .split(workDir).join('<WORK>')
    .split(/\r?\n/)
    .filter(line => !/^\s+at /.test(line)) // stack frames
    .map(line => line.replace(/file:\/\/\/\S+?\.ts:\d+(:\d+)?/g, '<SRC>'));
  return dropSourceExcerpts(lines)
    .map(line => {
      // A REPL line arrives as one redraw per keystroke ("? >? > r? > re...✔ > retract ...").
      const echo = line.match(/✔ > ?(.*)$/);
      if (/^\? >/.test(line)) return echo ? `> ${echo[1].trimEnd()}` : null;
      return line;
    })
    .filter(line => line !== null)
    .join('\n');
}

async function capture(tree, outDir) {
  rmSync(outDir, {recursive: true, force: true});
  mkdirSync(outDir, {recursive: true});
  const work = mkdtempSync(join(tmpdir(), 'rete-reasoner-golden-work-'));
  const problems = [];
  const record = (tag, r, sessionFile) => {
    writeFileSync(join(outDir, tag + '.out'), normalise(r.out, work) + `\n[exit ${r.code}]\n`);
    writeFileSync(join(outDir, tag + '.err'), normalise(r.err, work));
    if (existsSync(sessionFile)) {
      const pretty = JSON.stringify(JSON.parse(readFileSync(sessionFile, 'utf8')), null, 1);
      writeFileSync(join(outDir, tag + '.json'), normalise(pretty, work));
    }
    problems.push(...r.problems.map(p => `${tag}: ${p}`));
  };
  try {
    for (const [example, replLines] of Object.entries(examples)) {
      const file = join(work, example);
      const session = file.replace(/\.rete$/, '.json');
      const name = basename(example, '.rete');
      for (const [mode, args] of Object.entries(batchModes)) {
        copyFileSync(join(tree, example), file);
        rmSync(session, {force: true});
        record(`${name}.${mode}`, await runCli(tree, ['-f', file, '-l', ...args]), session);
      }
      // Interactive from a clean start, then the same lines again on the session it saved.
      copyFileSync(join(tree, example), file);
      rmSync(session, {force: true});
      const strat = example.startsWith('test2') ? ['-s', 'strat'] : [];
      record(`${name}.interactive`, await runCli(tree, ['-f', file, '-t', '-i', '-l', ...strat], replLines), session);
      record(`${name}.reload`, await runCli(tree, ['-f', file, '-t', '-i', ...strat], replLines), session);
    }
  } finally {
    rmSync(work, {recursive: true, force: true});
  }
  return problems;
}

// ------------------------------------------------------------------ revisions

function git(args, options = {}) {
  const r = spawnSync('git', args, {cwd: repoRoot, encoding: 'utf8', ...options});
  if (r.status !== 0) throw new Error(`git ${args.join(' ')} failed:\n${r.stderr}`);
  return r.stdout.trim();
}

/** A directory holding the given revision ('WORKTREE' = this checkout as it is), and a cleanup. */
function checkout(rev) {
  if (rev === 'WORKTREE') return {tree: repoRoot, cleanup() {}};
  const tree = mkdtempSync(join(tmpdir(), 'rete-reasoner-golden-tree-'));
  rmSync(tree, {recursive: true, force: true});
  git(['worktree', 'add', '--detach', tree, rev]);
  // Share this checkout's dependencies (node_modules/rete-next included).
  symlinkSync(join(repoRoot, 'node_modules'), join(tree, 'node_modules'), process.platform === 'win32' ? 'junction' : 'dir');
  return {
    tree,
    cleanup() {
      rmSync(join(tree, 'node_modules'), {force: true}); // the link only, never the target
      git(['worktree', 'remove', '--force', tree]);
    },
  };
}

const label = rev => rev === 'WORKTREE' ? 'worktree' : rev.replace(/[^A-Za-z0-9._-]/g, '_');

async function captureRev(rev, outDir) {
  const {tree, cleanup} = checkout(rev);
  try {
    process.stderr.write(`capturing ${rev === 'WORKTREE' ? 'the working tree' : rev} ...\n`);
    return await capture(tree, outDir);
  } finally {
    cleanup();
  }
}

// ------------------------------------------------------------------ main

async function main(argv) {
  if (argv[0] === 'capture') {
    if (!argv[1]) throw new Error('usage: golden.mjs capture <dir>');
    const problems = await captureRev('WORKTREE', resolve(argv[1]));
    problems.forEach(p => console.error('DRIVER: ' + p));
    console.log(`captured into ${resolve(argv[1])}`);
    return problems.length ? 2 : 0;
  }
  const base = argv[0] ?? 'HEAD';
  const head = argv[1] ?? 'WORKTREE';
  const outRoot = join(tmpdir(), 'rete-reasoner-golden');
  const baseDir = join(outRoot, 'base-' + label(base));
  const headDir = join(outRoot, 'head-' + label(head));
  const problems = [...await captureRev(base, baseDir), ...await captureRev(head, headDir)];
  if (problems.length) {
    // A lost REPL line makes two captures differ for no reason in the code: say so, don't diff.
    problems.forEach(p => console.error('DRIVER: ' + p));
    console.error('The REPL driver lost input; rerun before reading any difference.');
    return 2;
  }
  const diff = spawnSync('git', ['diff', '--no-index', '--no-color', basename(baseDir), basename(headDir)],
    {cwd: outRoot, encoding: 'utf8'});
  if (diff.status === 0) {
    console.log(`identical: ${base} and ${head === 'WORKTREE' ? 'the working tree' : head}`);
    return 0;
  }
  if (diff.status !== 1) throw new Error(diff.stderr);
  process.stdout.write(diff.stdout);
  console.log(`\noutputs kept in ${baseDir} and ${headDir}`);
  return 1;
}

main(process.argv.slice(2)).then(code => process.exit(code), e => {
  console.error(e.message ?? e);
  process.exit(2);
});
