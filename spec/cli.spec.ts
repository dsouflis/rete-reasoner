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
  let sent = 0;
  child.stdout.on('data', d => {
    stdout += d.toString();
    // Type the next line each time the REPL shows a fresh prompt.
    const prompts = stdout.split('>').length - 1;
    if (replLines.length && sent < replLines.length && prompts > sent) {
      child.stdin.write(replLines[sent++] + '\n');
    }
  });
  child.stderr.on('data', d => { stderr += d.toString(); });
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
});
