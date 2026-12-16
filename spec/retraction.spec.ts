// End-to-end truth-maintenance tests: run the CLI on a fixture in interactive mode, feed it
// commands one at a time, and check the working-memory dump printed after each one.
// index.ts runs the CLI at import time, so it is exercised as a child process.
import {expect} from 'chai';
import {spawn} from 'child_process';
import {copyFileSync, mkdtempSync, rmSync} from 'fs';
import {tmpdir} from 'os';
import {dirname, join} from 'path';
import {fileURLToPath} from 'url';

const here = dirname(fileURLToPath(import.meta.url));
const indexTs = join(here, '..', 'src', 'index.ts');
const fixtures = join(here, 'fixtures');

const WM_MARKER = 'The working memory consists of';
const READY_MARKER = 'Use "quit"';

/** One working-memory dump: WME text -> its printed justification list. */
type WorkingMemory = Map<string, string>;

function parseDump(segment: string): WorkingMemory {
  const wm: WorkingMemory = new Map();
  for (const line of segment.split(/\r?\n/)) {
    const m = line.match(/^\((.+?)\): (.*)$/);
    if (m) wm.set(m[1], m[2]);
  }
  return wm;
}

/**
 * Runs the fixture, then each command, waiting for a fresh working-memory dump after each.
 * Returns the dumps: index 0 is the initial fixed point, index i the state after commands[i-1].
 */
async function session(fixture: string, commands: string[]): Promise<WorkingMemory[]> {
  // Work on a copy: every run saves <name>.json next to its input file.
  const dir = mkdtempSync(join(tmpdir(), 'rete-reasoner-spec-'));
  const file = join(dir, fixture);
  copyFileSync(join(fixtures, fixture), file);
  const child = spawn(process.execPath, ['--import', 'tsx', indexTs, '-f', file, '-l', '-i'], {
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  let out = '';
  let err = '';
  const waiters: (() => void)[] = [];
  child.stdout.on('data', d => {
    out += d.toString().replace(/\x1b\[[0-9;?]*[A-Za-z]/g, '');
    waiters.splice(0).forEach(w => w());
  });
  child.stderr.on('data', d => { err += d.toString(); });
  const closed = new Promise<void>(resolve => child.on('close', () => resolve()));

  const count = (s: string) => out.split(s).length - 1;
  const waitFor = (pred: () => boolean) => new Promise<void>((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error(`timed out; stdout:\n${out}\nstderr:\n${err}`)), 20000);
    const check = () => {
      if (pred()) { clearTimeout(timer); resolve(); } else waiters.push(check);
    };
    check();
  });

  try {
    await waitFor(() => out.includes(READY_MARKER));
    for (let i = 0; i < commands.length; i++) {
      child.stdin.write(commands[i] + '\n');
      await waitFor(() => count(WM_MARKER) >= i + 2);
    }
    child.stdin.write('quit\n');
    await closed;
  } finally {
    child.kill();
    rmSync(dir, {recursive: true, force: true});
  }
  return out.split(WM_MARKER).slice(1).map(parseDump);
}

describe('truth maintenance (end to end)', function () {
  this.timeout(60000);

  it('keeps a WME derived by two productions when one loses its support', async () => {
    const [initial, afterOne, afterBoth] = await session('two-productions.rete', [
      'retract a src-one yes',
      'retract a src-two yes',
    ]);
    expect(initial.get('a claim yes')).to.include('rule one').and.include('rule two');
    expect(afterOne.has('a claim yes'), 'claim survives on rule two').to.equal(true);
    expect(afterOne.get('a claim yes')).to.include('rule two').and.not.include('rule one');
    expect(afterOne.has('a dependent yes'), 'its dependent survives too').to.equal(true);
    expect(afterBoth.has('a claim yes')).to.equal(false);
    expect(afterBoth.has('a dependent yes')).to.equal(false);
  });

  it('keeps a WME supported by two tokens of the same production when one goes', async () => {
    const [initial, afterOne] = await session('same-production-two-tokens.rete', ['retract p src yes']);
    expect(initial.has('a claim yes')).to.equal(true);
    expect(afterOne.has('a claim yes')).to.equal(true);
  });

  it('keeps an axiomatic WME when a production that also derived it loses support', async () => {
    const [initial, after] = await session('axiomatic-and-derived.rete', ['retract a src-one yes']);
    expect(initial.get('a claim yes')).to.include('Axiomatic').and.include('rule one');
    expect(after.has('a claim yes')).to.equal(true);
    expect(after.get('a claim yes')).to.include('Axiomatic').and.not.include('rule one');
  });

  it('keeps a derived WME when its axiomatic support is retracted', async () => {
    const [, after] = await session('axiomatic-and-derived.rete', ['retract a claim yes']);
    expect(after.get('a claim yes')).to.include('rule one').and.not.include('Axiomatic');
  });

  it('applies an override, then restores the default and its dependents when the override is retracted', async () => {
    const [initial, corrected, restored] = await session('default-override.rete', [
      'run (! (fx rate-correction r117))',
      'retract fx rate-correction r117',
    ]);
    expect(initial.has('fx rate r105')).to.equal(true);
    expect(initial.has('report uses r105')).to.equal(true);

    expect(corrected.has('fx rate r117')).to.equal(true);
    expect(corrected.has('fx rate r105'), 'default withdrawn').to.equal(false);
    expect(corrected.has('report uses r117')).to.equal(true);
    expect(corrected.has('report uses r105'), 'stale dependent withdrawn').to.equal(false);

    expect(restored.has('fx rate r105')).to.equal(true);
    expect(restored.has('fx rate r117')).to.equal(false);
    expect(restored.has('report uses r105')).to.equal(true);
    expect(restored.has('report uses r117')).to.equal(false);
  });
});
