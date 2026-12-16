// CLI behaviour that is not about the reasoner itself: options, files, process lifetime.
import {expect} from 'chai';
import {spawn} from 'child_process';
import {copyFileSync, existsSync, mkdtempSync, rmSync} from 'fs';
import {tmpdir} from 'os';
import {dirname, join} from 'path';
import {fileURLToPath} from 'url';

const here = dirname(fileURLToPath(import.meta.url));
const indexTs = join(here, '..', 'src', 'index.ts');

type CliResult = {stdout: string, stderr: string, code: number | null, sessionSaved: boolean};

/** Runs the CLI on a copy of a fixture, optionally typing REPL lines, and reports what happened. */
function cli(fixture: string, args: string[], replLines: string[] = []): Promise<CliResult> {
  const dir = mkdtempSync(join(tmpdir(), 'rete-reasoner-cli-'));
  const file = join(dir, fixture);
  copyFileSync(join(here, 'fixtures', fixture), file);
  const child = spawn(process.execPath, ['--import', 'tsx', indexTs, '-f', file, '-l', ...args]);
  let stdout = '', stderr = '';
  let lastOutput = Date.now();
  child.stdout.on('data', d => { stdout += d.toString(); lastOutput = Date.now(); });
  child.stderr.on('data', d => { stderr += d.toString(); lastOutput = Date.now(); });
  // Type each REPL line once the CLI has been quiet for a moment (it is then waiting at its prompt).
  const pending = [...replLines];
  const typer = setInterval(() => {
    if (pending.length && stdout.includes('Use "quit"') && Date.now() - lastOutput > 700) {
      child.stdin.write(pending.shift() + '\n');
      lastOutput = Date.now();
    }
  }, 100);
  child.on('close', () => clearInterval(typer));
  return new Promise(resolve => child.on('close', code => {
    const sessionSaved = existsSync(file.replace(/\.rete$/, '.json'));
    rmSync(dir, {recursive: true, force: true});
    resolve({stdout, stderr, code, sessionSaved});
  }));
}

describe('CLI', function () {
  this.timeout(60000);

  it('-c turns schema checking on', async () => {
    const without = await cli('schema-unchecked.rete', []);
    expect(without.stderr).not.to.include('No schema registered for attribute colour');
    const withFlag = await cli('schema-unchecked.rete', ['-c']);
    expect(withFlag.stderr).to.include('No schema registered for attribute colour');
  });

  it('reports a parse error in an interactive run and keeps the session going', async () => {
    const r = await cli('two-productions.rete', ['-i'], ['run (! (a b c)) )))', 'run (! (z z z))', 'quit']);
    expect(r.stderr).to.match(/Line 1, col/);
    expect(r.stdout, 'the next command still ran').to.include('(z z z): [Axiomatic]');
    expect(r.stdout).to.include('Have a nice day');
    expect(r.sessionSaved).to.equal(true);
  });

  it('still stops on a parse error in the productions file', async () => {
    const r = await cli('unparseable.rete', []);
    expect(r.stderr).to.match(/Line \d+, col/);
    expect(r.sessionSaved).to.equal(false);
  });
});
