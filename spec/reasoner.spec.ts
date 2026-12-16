// The reasoner core used as a library, without the CLI.
import {expect} from 'chai';
import {readFileSync} from 'fs';
import {dirname, join} from 'path';
import {fileURLToPath} from 'url';
import {Logger, Reasoner, ReasonerOptions} from '../src/reasoner';

const fixtures = join(dirname(fileURLToPath(import.meta.url)), 'fixtures');
const fixture = (name: string) => readFileSync(join(fixtures, name), 'utf8');

function silentReasoner(options: ReasonerOptions = {}) {
  const messages: string[] = [];
  const logger: Logger = {
    log: (...a) => messages.push(a.join(' ')),
    warn: (...a) => messages.push(a.join(' ')),
    error: (...a) => messages.push(a.join(' ')),
  };
  return {reasoner: new Reasoner({...options, logger}), messages};
}

/** WME text -> production names (or 'axiomatic'/'defuzzification') justifying it. */
function supports(reasoner: Reasoner): Map<string, string[]> {
  return new Map(reasoner.justifications.map(j => [
    j.wme.toString(),
    j.justifications.map(jj => 'prod' in jj ? jj.prod : 'axiomatic' in jj ? 'axiomatic' : 'defuzzification'),
  ]));
}

describe('Reasoner (library use)', () => {
  it('loads, runs to a fixed point and retracts through the API', () => {
    const {reasoner} = silentReasoner();
    expect(reasoner.load(fixture('two-productions.rete'))).to.equal(true);
    reasoner.run();
    expect(supports(reasoner).get('(a claim yes)')).to.deep.equal(['rule one', 'rule two']);

    expect(reasoner.retract('a', 'src-one', 'yes')).to.equal(true);
    expect(supports(reasoner).get('(a claim yes)')).to.deep.equal(['rule two']);
    expect(supports(reasoner).has('(a dependent yes)')).to.equal(true);
  });

  it('routes all output through the injected logger', () => {
    const {reasoner, messages} = silentReasoner({trace: true});
    reasoner.load(fixture('two-productions.rete'));
    reasoner.run();
    reasoner.showKnowledgeBase();
    expect(messages[0]).to.equal('No conflict resolution strategy specified, defaulting to: firstMatch');
    expect(messages).to.include('Firing production "rule one"');
    expect(messages.some(m => m.startsWith('The working memory consists of'))).to.equal(true);
  });

  it('throws on a parse error by default', () => {
    const {reasoner} = silentReasoner();
    expect(() => reasoner.load('(! (a b c)) )))')).to.throw();
  });

  it('accepts a custom conflict resolution strategy', () => {
    const fired: string[] = [];
    const {reasoner} = silentReasoner({
      strategy: {
        name: 'lastMatch',
        fnc: conflicts => {
          const c = conflicts[conflicts.length - 1];
          fired.push(c.productionSpec.production.rhs);
          return c;
        },
      },
    });
    reasoner.load(fixture('two-productions.rete'));
    reasoner.run();
    expect(fired[0]).to.equal('rule two');
  });

  it('round-trips a session through exportSession/importSession', () => {
    const {reasoner} = silentReasoner();
    reasoner.load(fixture('two-productions.rete'));
    reasoner.run();
    const session = JSON.parse(JSON.stringify(reasoner.exportSession()));
    const {reasoner: restored} = silentReasoner();
    restored.importSession(session);
    expect(supports(restored)).to.deep.equal(supports(reasoner));
  });
});

describe('Reasoner cycle limit', () => {
  it('gives every run its own cycle budget, so a long session keeps reaching fixed points', () => {
    const {reasoner} = silentReasoner();
    reasoner.load(fixture('chain.rete'));
    // Each fact needs two firings (step one, then step two). 120 runs far exceed 100 cycles in total.
    for (let i = 0; i < 120; i++) {
      reasoner.loadAndRun(`(! (n${i} src yes))`);
      expect(supports(reasoner).has(`(n${i} derived yes)`), `run ${i} reached its fixed point`).to.equal(true);
    }
  });

  it('still stops a single run at the cycle limit', () => {
    const {reasoner} = silentReasoner({maxCycles: 1});
    reasoner.load(fixture('chain.rete'));
    reasoner.loadAndRun('(! (n0 src yes))');
    expect(supports(reasoner).has('(n0 mid yes)')).to.equal(true);
    expect(supports(reasoner).has('(n0 derived yes)')).to.equal(false);
  });
});

describe('Reasoner stratifiedManual strategy across runs', () => {
  const flyFacts = (r: Reasoner) => [...supports(r).keys()].filter(w => / fly | hunting/.test(w)).sort();

  it('keeps working after the first run, and strata left behind stay behind', () => {
    const {reasoner} = silentReasoner({strategy: 'strat'});
    reasoner.load(fixture('stratified-defaults.rete'));
    reasoner.run();
    const initial = flyFacts(reasoner);
    expect(initial).to.include('(robbin fly can)');

    // A later run must neither crash nor revisit stratum 1 (which would flip robbin's default).
    expect(() => reasoner.loadAndRun('(! (zzz is-a fish))')).not.to.throw();
    expect(() => reasoner.loadAndRun('(! (yyy is-a fish))')).not.to.throw();
    expect(flyFacts(reasoner)).to.deep.equal(initial);
  });

  it('applies later changes in the last stratum only (documented limitation)', () => {
    const {reasoner} = silentReasoner({strategy: 'strat'});
    reasoner.load(fixture('stratified-defaults.rete'));
    reasoner.run();
    expect(() => reasoner.retract('dodo', 'fly', 'cannot')).not.to.throw();
    const facts = flyFacts(reasoner);
    expect(facts).not.to.include('(dodo hunting-possible-by chasing)'); // last-stratum rule withdrawn
    expect(facts).not.to.include('(dodo fly can)'); // default not re-derived: its strata are behind
  });
});

describe('Reasoner schema checking', () => {
  it('checks WMEs in a knowledge base without fuzzy variables instead of crashing', () => {
    const {reasoner, messages} = silentReasoner();
    expect(() => reasoner.load('#schemacheck on\n#schema _ is-a _\n(! (a is-a b) (a colour red))')).not.to.throw();
    expect(messages).to.include('No schema registered for attribute colour');
    expect(messages).not.to.include('No schema registered for attribute is-a');
  });

  it('checks every condition of a production, also those after a fuzzy one', () => {
    const {reasoner, messages} = silentReasoner();
    reasoner.load([
      '#fuzzy kind lh low:sigmoid -4 0.3, high:sigmoid 4 0.7',
      '#fuzzy var level lh',
      '#schemacheck on',
      '#schema _ is-a _',
      '((<x> level high) (<x> colour red) -> "p" (! (<x> is-a alarm)))',
    ].join('\n'));
    expect(messages).to.include('No schema registered for attribute colour');
  });

  it('explains a WME derived through a negated condition', () => {
    const {reasoner} = silentReasoner();
    reasoner.load(fixture('default-override.rete'));
    reasoner.run();
    const wme = reasoner.rete.findWME('fx', 'rate', 'r105')!;
    let explanation = '';
    expect(() => { explanation = reasoner.explain(wme); }).not.to.throw();
    expect(explanation).to.include('[default rate]');
    expect(explanation).to.include('(no match for a negated condition)');
    expect(explanation).not.to.include('#dummy');
  });
});

describe('Reasoner session round trip with pending removals', () => {
  // Both fixtures end a run with a fired token that has since left its production's match set:
  // left behind by the stratified strategy, or cut off by the cycle limit while oscillating.
  for (const [fixtureName, strategy] of [['stratified-defaults.rete', 'strat'], ['oscillating-defaults.rete', 'firstMatch']]) {
    it(`restores every justification (${fixtureName})`, () => {
      const {reasoner} = silentReasoner({strategy});
      reasoner.load(fixture(fixtureName));
      reasoner.run();
      const session = JSON.parse(JSON.stringify(reasoner.exportSession()));
      const {reasoner: restored} = silentReasoner({strategy});
      restored.importSession(session);
      for (const j of restored.justifications) {
        for (const jj of j.justifications) {
          if ('prod' in jj) expect(jj.token, `token of ${jj.prod} for ${j.wme}`).to.not.equal(undefined);
        }
      }
      expect(supports(restored)).to.deep.equal(supports(reasoner));
      expect(() => restored.showKnowledgeBase()).not.to.throw();
    });
  }

  it('processes a pending removal after the reload exactly as it would have before', () => {
    const run = (reload: boolean) => {
      const {reasoner} = silentReasoner();
      reasoner.load(fixture('oscillating-defaults.rete'));
      reasoner.run();
      let r = reasoner;
      if (reload) {
        r = silentReasoner().reasoner;
        r.importSession(JSON.parse(JSON.stringify(reasoner.exportSession())));
      }
      r.retract('dodo', 'fly', 'cannot');
      return supports(r);
    };
    expect(run(true)).to.deep.equal(run(false));
  });
});
