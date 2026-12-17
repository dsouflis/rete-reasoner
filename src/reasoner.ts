// The reasoner core: a Rete network (rete-next) plus this project's layers on top of it —
// RHS assertions, the justification-based truth maintenance system, conflict resolution
// strategies, strata, schema checking, fuzzy inference and session (de)serialization.
// No I/O of its own: messages go through an injectable Logger, files are the caller's business.
import {
  AggregateCondition,
  Condition,
  deserializeCondition,
  evalVariablesInToken,
  Field,
  FieldType,
  FuzzySystem,
  FuzzyWME,
  GenericCondition,
  NegativeCondition,
  PositiveCondition,
  ProductionNode,
  Rete,
  SerializedGenericCondition,
  SerializedNetwork,
  serializeCondition,
  Token,
  WME,
} from 'rete-next/index';
import {ParseError, parseRete, ParseSuccess} from 'rete-next/productions0';
import {withoutProductionJustification} from './tms';
import {
  DeclaredFuzzyVariable,
  FuzzyValDefinition,
  FuzzyVariableKind,
  MinMaxFuzzySystem,
  MultiplicativeFuzzySystem,
} from './fuzzy';

export type ProductionJustification = {
  token:Token,
  prod: string,
};
export type DefuzzificationJustification = {
  wmes: FuzzyWME[],
};
export type AxiomaticJustification = {
  axiomatic: true,
}
export type Justification = ProductionJustification | DefuzzificationJustification | AxiomaticJustification;
export type ProductionSpec = {
  production: ProductionNode,
  rhsAssert?: GenericCondition[],
}
export type ConflictItem = {
  productionSpec: ProductionSpec,
  tokensToAddOrRemove: [Token[], Token[]],
}
export type Query = {
  lhs: GenericCondition[],
  variables: string[],
}
export type WMEJustification = {
  wme: WME,
  justifications: Justification[],
};

type SerializedJustification =
  | { kind: 'prod', prod: string, tokenWmes: string[] }
  | { kind: 'wmes', wmes: string[] }
  | { kind: 'axiomatic' };

type SerializedWMEJustification = {
  wme: string, // WME.toString()
  justifications: SerializedJustification[],
};

/** Picks the production to fire from the conflict set; `undefined` ends the run. */
export type ConflictResolutionFunction = (conflicts: ConflictItem[], reasoner: Reasoner) => ConflictItem | undefined;
export type ConflictResolutionStrategy = {
  name: string,
  fnc: ConflictResolutionFunction,
}

export type PatternsForAttribute = {
  id: undefined | string,
  val: undefined | string,
  description: undefined | string,
}

export type SerializedSession = {
  network: SerializedNetwork, // from rete-next
  justifications: SerializedWMEJustification[],
  rhsAsserts: (SerializedGenericCondition[] | null)[], // parallel to network.productions
  strata: number[][], // indices into the productions array
  queries: { lhs: SerializedGenericCondition[], variables: string[] }[],
  patternsForAttributes: { [attr: string]: PatternsForAttribute[] }, // already plain data
  schemaCheck: boolean,
  fuzzyVariableKinds: FuzzyVariableKind[], // already plain data
  fuzzyVariableRegistrations: { name: string, kind: FuzzyVariableKind }[], // rete.fuzzyVariables, in order
  fuzzySystem?: 'min-max' | 'multiplicative',
  nonDeterministicFixpointPossible: boolean,
};

export interface Logger {
  log(...args: unknown[]): void,
  warn(...args: unknown[]): void,
  error(...args: unknown[]): void,
}

export interface ReasonerOptions {
  /** A built-in strategy's name or a case-insensitive prefix of it, or a custom strategy. */
  strategy?: string | ConflictResolutionStrategy,
  schemaCheck?: boolean,
  /** Reactive (TMS-free) operation; see README's "Reactive Operation". */
  reactive?: boolean,
  trace?: boolean,
  logger?: Logger,
  /** Called with the parser's message when Rete text fails to parse. Default: throw an Error. */
  onParseError?: (message: string | undefined) => void,
  /** Most productions fired by one run() before it stops. Default MAX_CYCLES. */
  maxCycles?: number,
  /** Actions keyed by production name; see ProductionAction. A production may have an action and no `(! ...)`. */
  actions?: {[production: string]: ProductionAction},
}

/** A fact an action asserts: (identifier attribute value), all constants. */
export type ActionTriple = [string, string, string];
export interface ActionContext {
  /** The production's name (its RHS string), which is also the action's key. */
  production: string,
  /** Values of the production's variables in this token. */
  bindings: {[variable: string]: string},
  token: Token,
  /** The token's WMEs, without the placeholders rete-next puts where a negated condition holds. */
  wmes: WME[],
  reasoner: Reasoner,
}
/**
 * Runs when its production fires, once per new token. What it returns is asserted together with the production's
 * own `(! ...)` assertions and is justified by the same {prod, token}: when the token goes, so does the output.
 * A synchronous action works with run() and runAsync(); one that returns a Promise needs runAsync().
 */
export type ProductionAction = (context: ActionContext) => ActionTriple[] | Promise<ActionTriple[]>;

export const MAX_CYCLES = 100;

export function formatQueryResults(stringToStringMaps: {[variable: string]: string}[]): string[] {
  const lines = [stringToStringMaps.length ? 'Yes.' : 'No.'];
  for (let i = 0; i < stringToStringMaps.length; i++) {
    const stringToStringMap = stringToStringMaps[i];
    let entries = Object.entries(stringToStringMap);
    for (const [key, value] of entries) {
      lines.push(`${i}||${key}:${value}`);
    }
  }
  return lines;
}

/** rete-next puts a (#dummy #dummy #dummy) WME in a token where a negated condition is satisfied. */
function isNegationPlaceholder(wme: WME) {
  return wme.fields[0] === '#dummy' && wme.fields[1] === '#dummy' && wme.fields[2] === '#dummy';
}

const stratumDirective = '#stratum';
const schemaCheckDirective = '#schemacheck';
const schemaDirective = '#schema';
const fuzzyDirective = '#fuzzy';

export class Reasoner {
  readonly rete = new Rete();
  readonly productions: ProductionSpec[] = [];
  strata: ProductionSpec[][] = [[]];
  readonly queries: Query[] = [];
  justifications: WMEJustification[] = [];
  nonDeterministicFixpointPossible = false;
  readonly patternsForAttributes: {[attr:string]:PatternsForAttribute[]} = {};
  schemaCheck: boolean | undefined;
  fuzzySystem: FuzzySystem | undefined;
  readonly fuzzyVariableKinds: FuzzyVariableKind[] = [];
  readonly conflictResolutionStrategies: ConflictResolutionStrategy[] = [
    {
      name: 'firstMatch',
      fnc: conflicts => conflicts[0],
    },
    {
      name: 'stratifiedManual',
      fnc: (conflicts, reasoner) => reasoner.stratifiedManual(conflicts),
    },
  ];
  selectedConflictResolutionStrategy: ConflictResolutionStrategy;
  /** Stratum the stratifiedManual strategy is currently drawing from. */
  currentStratum = 0;
  /** Cycle counter of the current (or last) run(), starting from 1. */
  cycle = 1;
  /** Most productions fired by one run(). */
  readonly maxCycles: number;

  private stratumBeingRead = 0;
  private readonly reactive: boolean;
  private readonly trace: boolean;
  private readonly logger: Logger;
  private readonly onParseError: (message: string | undefined) => void;
  private readonly actions: {[production: string]: ProductionAction};

  constructor(options: ReasonerOptions = {}) {
    this.schemaCheck = options.schemaCheck;
    this.reactive = !!options.reactive;
    this.trace = !!options.trace;
    this.logger = options.logger ?? console;
    this.onParseError = options.onParseError ?? (message => { throw new Error(message); });
    this.maxCycles = options.maxCycles ?? MAX_CYCLES;
    this.actions = options.actions ?? {};

    this.selectedConflictResolutionStrategy = this.conflictResolutionStrategies[0];
    const strategy = options.strategy;
    if(!strategy) {
      this.logger.warn(`No conflict resolution strategy specified, defaulting to: ${this.selectedConflictResolutionStrategy.name}`);
    } else if (typeof strategy !== 'string') {
      this.selectedConflictResolutionStrategy = strategy;
    } else {
      const found = this.conflictResolutionStrategies.find(crs => crs.name.toLowerCase().startsWith(strategy.toLowerCase()));
      if(found) {
        this.selectedConflictResolutionStrategy = found;
        this.logger.log(`Conflict resolution strategy specified: ${this.selectedConflictResolutionStrategy.name}`);
      } else {
        this.logger.warn(`Conflict resolution strategy specified was not found, defaulting to: ${this.selectedConflictResolutionStrategy.name}`);
      }
    }
  }

  // ---------------------------------------------------------------- schema checking

  private tryMatchPatternInWME(wme: WME, patternsForAttribute: PatternsForAttribute[]) {
    for (const patternForAttribute of patternsForAttribute) {
      const {id, val} = patternForAttribute;
      let ok = true;
      if(id) {
        const idPat = wme.fields[0];
        ok &&= id === idPat;
      }
      if(val) {
        const valPat = wme.fields[2];
        ok &&= val === valPat;
      }
      if(ok) {
        return true;
      }
    }
    return false;
  }

  private tryMatchPatternInCondition(cond: Condition, patternsForAttribute: PatternsForAttribute[]) {
    for (const patternForAttribute of patternsForAttribute) {
      const {id, val} = patternForAttribute;
      let okId = true;
      let okVal = true;
      if(id && cond.attrs[0] instanceof Field && (cond.attrs[0] as Field).type === FieldType.Const) {
        const idPat = (cond.attrs[0] as Field).v;
        okId= id === idPat;
      }
      if(val && cond.attrs[2] instanceof Field && (cond.attrs[2] as Field).type === FieldType.Const) {
        const valPat = (cond.attrs[2] as Field).v;
        okVal = val === valPat;
      }
      if(okId && okVal) {
        return true;
      }
    }
    return false;
  }

  private checkWMEAgainstSchema(wme: WME) {
    const attr = wme.fields[1];
    if(this.rete.isFuzzyVariable(attr)) {
      return;
    }
    const patternsForAttribute = this.patternsForAttributes[attr];
    if (!patternsForAttribute ) {
      this.logger.warn(`No schema registered for attribute ${attr}`);
    } else {
      const ok = this.tryMatchPatternInWME(wme, patternsForAttribute);
      if (!ok) {
        this.logger.warn(`No schema pattern matches WME ${wme.toString()}`);
      }
    }
  }

  private checkConditionsAgainstSchema(lhs: GenericCondition[]) {
    for (const cond of lhs) {
      if(cond instanceof Condition && cond.attrs[1] instanceof Field && (cond.attrs[1] as Field).type === FieldType.Const) {
        const attr = (cond.attrs[1] as Field).v;
        if(this.rete.isFuzzyVariable(attr)) {
          continue;
        }
        const patternsForAttribute = this.patternsForAttributes[attr];
        if(!patternsForAttribute) {
          this.logger.warn(`No schema registered for attribute ${attr}`);
        } else {
          const ok = this.tryMatchPatternInCondition(cond, patternsForAttribute);
          if(!ok) {
            this.logger.warn(`No schema pattern matches condition ${cond.toString()}`);
          }
        }
        if(cond instanceof AggregateCondition) {
          this.checkConditionsAgainstSchema(cond.innerConditions);
        }
      } else if('negativeConditions' in cond) { //instanceof does not work!
        this.checkConditionsAgainstSchema(cond.negativeConditions);
      } else if('positiveConditions' in cond) { //instanceof does not work!
        this.checkConditionsAgainstSchema(cond.positiveConditions);
      }
    }
  }

  // ---------------------------------------------------------------- loading text

  private parseAndExecute(input: string): boolean {
    let changed = false;
    const reteParseProductions = parseRete(input);

    if(!('specs' in reteParseProductions)) {
      let parseError = reteParseProductions as ParseError;
      this.onParseError(parseError.error);
      return false;
    }
    const parsedProductions = reteParseProductions as ParseSuccess;

    for (const {lhs, rhs, rhsAssert, variables} of parsedProductions.specs) {
      if (!rhs && !rhsAssert && !variables) { //Assert
        let wmes = this.rete.addWMEsFromConditions(lhs);
        this.trace && this.logger.log(`Added ${wmes[0].length} WME${wmes[0].length === 1 ? '' : 's'}`);
        for (const wme of wmes[0]) {
          this.justifications.push({wme, justifications: [{axiomatic: true}]});
          this.schemaCheck && this.checkWMEAgainstSchema(wme);
        }
        changed = true;
      } else if (variables && !rhsAssert) { //Query
        this.queries.push({lhs, variables});
        this.schemaCheck && this.checkConditionsAgainstSchema(lhs);
        const stringToStringMaps = this.rete.query(lhs, variables);
        for (const line of formatQueryResults(stringToStringMaps)) {
          this.logger.log(line);
        }

      } else if (rhs) {
        const unsafeCondition = !!lhs.find(c => c instanceof AggregateCondition
          || c instanceof NegativeCondition || c instanceof PositiveCondition
        );
        this.nonDeterministicFixpointPossible ||= unsafeCondition;
        let production = this.rete.addProduction(lhs, rhs);
        const productionSpec = {
          production,
          rhsAssert,
        };
        this.productions.push(productionSpec);
        this.strata[this.stratumBeingRead].push(productionSpec);
        this.trace && this.logger.log(`Added production: "${rhs}"`);
        if (this.schemaCheck) {
          this.checkConditionsAgainstSchema(lhs);
          rhsAssert && this.checkConditionsAgainstSchema(rhsAssert);
        }
        changed = true;
      }
    }

    return changed;
  }

  private executeDirective(dir: string) {
    if(dir.startsWith(stratumDirective)) {
      this.strata.push([]);
      this.stratumBeingRead++;
      this.trace && this.logger.log(`Now reading stratum #${this.stratumBeingRead}`);
    } else if(dir.startsWith(schemaCheckDirective)) {
      const s = dir.substring(schemaCheckDirective.length).trim();
      if(!['on', 'off'].includes(s)) {
        this.logger.warn(`Malformed directive ${dir}`);
        return;
      }
      this.schemaCheck = s === 'on';
    } else if(dir.startsWith(schemaDirective)) {
      const patterns = dir.substring(schemaDirective.length).trim();
      const strings = patterns.split(' ');
      if(strings.length < 3 || strings[1] === '_') {
        this.logger.warn(`Malformed directive ${dir}`);
        return;
      }
      const [id, attr, val] = strings;
      if(!this.patternsForAttributes[attr]) {
        this.patternsForAttributes[attr] = [];
      }
      const description = strings.slice(3).join(' ');
      this.patternsForAttributes[attr].push({
        id: id === '_' ? undefined : id,
        val: val === '_' ? undefined : val,
        description: description || undefined,
      });
    } else if(dir.startsWith(fuzzyDirective)) {
      this.fuzzyDirectiveHandling(dir.substring(fuzzyDirective.length).trim());
    }
  }

  private fuzzyDirectiveHandling(prompt: string) {
    if(prompt.toLowerCase().startsWith('system')) {
      const s = prompt.substring(6).trim();
      if(s === 'min-max') {
        this.fuzzySystem = new MinMaxFuzzySystem();
      } else if(s === 'multiplicative') {
        this.fuzzySystem = new MultiplicativeFuzzySystem();
      } else {
        this.logger.warn(`Unknown fuzzy system ${s}`);
      }
    } else if(prompt.toLowerCase().startsWith('kind')) {
      const defn = prompt.toLowerCase().substring('kind'.length).trim();
      const fistSpace = defn.indexOf(' ');
      if(fistSpace < 0) {
        this.logger.error(`Malformed fuzzy kind command ${prompt}`)
        return;
      }
      const name = defn.substring(0, fistSpace).trim();
      const vals = defn.substring(fistSpace).trim();
      const valueDefinitions = vals.split(',').map(s => s.trim());
      const definitions: FuzzyValDefinition[] = [];
      for (const valueDefinition of valueDefinitions) {
        const [name, def] = valueDefinition.split(':').map(s => s.trim());
        const [fnc, aS, cS] = def.split(' ').map(s => s.trim());
        if(fnc !== 'sigmoid') {
          this.logger.error(`Only 'sigmoid' membership function can be currently used. Invalid function: ${fnc}`);
          return;
        }
        const a = parseFloat(aS);
        const c = parseFloat(cS);
        if(Number.isNaN(a) || Number.isNaN(c)) {
          this.logger.error(`Invalid 'a' and 'c' values for sigmoid function: ${a}, ${c}`);
          return;
        }
        definitions.push({
          name,
          a,
          c
        });
      }
      this.fuzzyVariableKinds.push({
        name,
        definitions,
      });
    } else if(prompt.toLowerCase().startsWith('var')) {
      const varnamekind = prompt.toLowerCase().substring('var'.length).trim();
      const [varname, kind] = varnamekind.split(' ');
      const found = this.fuzzyVariableKinds.find(x => x.name === kind);
      if(!found) {
        this.logger.error(`Undeclared fuzzy variable kind ${kind}`)
        return;
      }
      const declaredFuzzyVariable = new DeclaredFuzzyVariable(varname, found);
      this.rete.addFuzzyVariable(declaredFuzzyVariable);
    } else {
      this.logger.error(`Malformed fuzzy command ${prompt}`)
    }
  }

  /**
   * Reads Rete text: `#` directive lines, asserts, productions and queries (queries also run
   * immediately). Returns whether anything that needs a run was added.
   */
  load(input: string): boolean {
    const lines = input.split('\n');
    let clauses = '';
    for (const line of lines) {
      const trimmedLine = line.trim();
      if(trimmedLine.startsWith('#')) {
        this.executeDirective(trimmedLine);
        if(clauses) {
          this.parseAndExecute(clauses);
          clauses = '';
        }
      } else {
        clauses += line + '\n';
      }
    }
    clauses = clauses.trim();
    if(clauses) {
      return this.parseAndExecute(clauses);
    }
    return false;
  }

  /** Loads Rete text and, if it added anything, runs to a fixed point. */
  loadAndRun(input: string): boolean {
    const changed = this.load(input);
    if (changed) {
      this.run();
    }
    return changed;
  }

  // ---------------------------------------------------------------- running

  /**
   * Fires from the current stratum, moving to the next one when it has nothing to fire. Strata
   * left behind are never revisited, in later runs either: that is what keeps the README's
   * prepare/commit default-logic encoding stable. Once every stratum is exhausted, the pointer
   * stays on the last one, so later runs can only fire last-stratum productions.
   */
  private stratifiedManual(conflicts: ConflictItem[]): ConflictItem | undefined {
    for (; this.currentStratum < this.strata.length; this.currentStratum++) {
      const productionRhses = this.strata[this.currentStratum].map(x => x.production.rhs);
      const found = conflicts.find(c => productionRhses.includes(c.productionSpec.production.rhs));
      if(found) {
        return found;
      }
    }
    this.currentStratum = this.strata.length - 1;
    return undefined;
  }

  findConflictSet() {
    const conflicts: ConflictItem[] = [];
    for (const productionSpec of this.productions) {
      const tokensToAddOrRemove = productionSpec.production.canFire();
      if (tokensToAddOrRemove[0].length + tokensToAddOrRemove[1].length) {
        conflicts.push({
          productionSpec,
          tokensToAddOrRemove,
        })
      }
    }
    return conflicts;
  }

  private tokenToMu(token: Token): number | undefined {
    const fuzzyWMEs = token.toArray().filter(x => x instanceof FuzzyWME);
    let mu: number | undefined = fuzzyWMEs.length && this.fuzzySystem ?
      this.fuzzySystem.computeConjunction(...fuzzyWMEs.flatMap(w => ((w as FuzzyWME).μ))) :
      undefined;
    return mu;
  }

  private propagateMu(wme: FuzzyWME) {
    const propagateMuAux = (remaining: FuzzyWME[], visited: FuzzyWME[]) => {
      const [wme, ...rest] = remaining;
      if(visited.includes(wme)) {
        propagateMuAux(rest, visited);
        return;
      }
      let wmeJustification = this.justifications.find(j => j.wme === wme);
      if(!wmeJustification) {
        this.logger.warn(`No justification found for ${wme.toString()}`);
        return;
      }
      const productionJustifications = wmeJustification.justifications
        .filter(jj => 'prod' in jj)
        .map(jj => jj as ProductionJustification);
      const mus = productionJustifications
        .map(jj => this.tokenToMu(jj.token))
        .filter(n => n !== undefined)
        .map(n => n as number)
      ;
      const cumulativeMu = this.fuzzySystem!.computeDisjunction(...mus);
      wme.μ = cumulativeMu;
      rest.length && propagateMuAux(rest, [wme, ...visited]);
    };
    propagateMuAux([wme], []);
  }

  /**
   * Fires productions until the conflict set is empty or maxCycles productions have fired.
   * The budget is per run: a retraction or assertion late in a long session gets the full budget.
   * Throws if an action returns a Promise; use runAsync() for those.
   */
  run() {
    this.cycle = 1;
    do {
      const firing = this.startFiring();
      if (!firing) {
        break;
      }
      for (const token of firing.tokensToAdd) {
        const bindings = this.bindingsOf(firing.conflictItem, token);
        const result = this.callAction(firing.conflictItem, token, bindings);
        if (result instanceof Promise) {
          throw new Error(`The action of production "${firing.conflictItem.productionSpec.production.rhs}" is asynchronous: use runAsync()`);
        }
        this.assertForToken(firing.conflictItem, token, bindings, result);
      }
    } while (this.cycle++ < this.maxCycles);
  }

  /**
   * As run(), awaiting each action before the next firing. Nothing else may change working memory until it settles.
   */
  async runAsync() {
    this.cycle = 1;
    do {
      const firing = this.startFiring();
      if (!firing) {
        break;
      }
      for (const token of firing.tokensToAdd) {
        const bindings = this.bindingsOf(firing.conflictItem, token);
        const result = await this.callAction(firing.conflictItem, token, bindings);
        this.assertForToken(firing.conflictItem, token, bindings, result);
      }
    } while (this.cycle++ < this.maxCycles);
  }

  /**
   * One cycle up to the assertions: picks a production, fires it, and withdraws the support of tokens it lost.
   * Returns undefined when nothing can fire.
   */
  private startFiring(): {conflictItem: ConflictItem, tokensToAdd: Token[]} | undefined {
    this.trace && this.logger.log(`### Cycle ${this.cycle}`);
    const conflicts = this.findConflictSet();
    if (conflicts.length === 0) {
      this.trace && this.logger.log('No more productions');
      return undefined;
    }
    const conflictItem = this.selectedConflictResolutionStrategy.fnc(conflicts, this);
    if (!conflictItem) {
      this.trace && this.logger.log('No more productions');
      return undefined;
    }
    let production = conflictItem.productionSpec.production;
    this.trace && this.logger.log(`Firing production "${production.rhs}"`);
    let [tokensToAdd, tokensToRemove] = production.willFire();
    if (!this.reactive) {
      for (const token of tokensToRemove) {
        const foundJustifications = this.justifications
          .filter(j => j.justifications
            .filter(jj => 'prod' in jj).map(jj => jj as ProductionJustification)
            .find(jj => jj.prod === production.rhs && jj.token === token));
        for (const foundJustification of foundJustifications) {
          foundJustification.justifications = withoutProductionJustification(
            foundJustification.justifications, production.rhs, token);
          if (foundJustification.justifications.length === 0) {
            this.trace && this.logger.log(`No justifications left, will be removed:`, foundJustification.wme.toString());
            this.rete.removeWME(foundJustification.wme);
          } else if (this.fuzzySystem && foundJustification.wme instanceof FuzzyWME) {
            // The WME survives on its remaining support; its membership must reflect that support only.
            this.propagateMu(foundJustification.wme);
          }
        }
      }
    }
    this.justifications = this.justifications.filter(j => j.justifications.length);
    const hasAssertions = conflictItem.productionSpec.rhsAssert || this.actions[production.rhs];
    return {conflictItem, tokensToAdd: hasAssertions ? tokensToAdd : []};
  }

  private bindingsOf(conflictItem: ConflictItem, token: Token) {
    const production = conflictItem.productionSpec.production;
    return evalVariablesInToken(
      Object.keys(production.locationsOfAllVariablesInConditions),
      production.locationsOfAllVariablesInConditions,
      token
    );
  }

  private callAction(conflictItem: ConflictItem, token: Token, bindings: {[variable: string]: string}) {
    const name = conflictItem.productionSpec.production.rhs;
    const action = this.actions[name];
    if (!action) {
      return [];
    }
    const wmes = token.toArray().filter(w => !isNegationPlaceholder(w));
    return action({production: name, bindings: {...bindings}, token, wmes, reasoner: this});
  }

  /** Asserts the production's `(! ...)` conditions plus an action's triples for one token, justified by {prod, token}. */
  private assertForToken(conflictItem: ConflictItem, token: Token, variablesInToken: {[variable: string]: string},
                         actionTriples: ActionTriple[]) {
    const production = conflictItem.productionSpec.production;
    const conditions: GenericCondition[] = [
      ...(conflictItem.productionSpec.rhsAssert ?? []),
      ...actionTriples.map(([i, a, v]) => new Condition(Field.constant(i), Field.constant(a), Field.constant(v))),
    ];
    let mu: number | undefined = this.tokenToMu(token);
    const [wmesAdded, wmesExisting] = this.rete.addWMEsFromConditions(conditions, variablesInToken, mu);
    for (const wme of wmesAdded) {
      if (!this.reactive) {
        this.justifications.push({
          wme,
          justifications: [{
            prod: production.rhs,
            token,
          }]
        })
      } else {
        this.justifications.push({wme, justifications: [{axiomatic: true}]});
      }
    }
    this.trace && wmesAdded.length && this.logger.log('Added ', wmesAdded.map(w => w.toString()).join());
    for (const wme of wmesExisting) {
      if (!this.reactive) {
        let wmeJustification = this.justifications.find(j => j.wme === wme);
        if (wmeJustification) {
          wmeJustification.justifications.push({
            prod: production.rhs,
            token,
          });
          if (this.fuzzySystem && wme instanceof FuzzyWME) {
            this.propagateMu(wme);
          }
        }
      } else {
        this.retractWMEandJustifications(wme);
      }
    }
    if(this.trace) {
      if (!this.reactive) {
        wmesExisting.length && this.logger.log('Added justifications for', wmesExisting.map(w => w.toString()).join());
      }
    }
    this.runDefuzzification();
  }

  /** Re-runs every query read so far and logs the results. */
  runQueries() {
    if (this.queries.length) {
      this.trace && this.logger.log(`Running ${this.queries.length} ${this.queries.length === 1 ? 'query' : 'queries'}`);
      for (const query of this.queries) {
        const {lhs, variables} = query;
        const stringToStringMaps = this.rete.query(lhs, variables);
        for (const line of formatQueryResults(stringToStringMaps)) {
          this.logger.log(line);
        }
      }
    }
  }

  runDefuzzification() {
    for (const fuzzyVariable of this.rete.fuzzyVariables) {
      const attr = fuzzyVariable.getName();
      if(!fuzzyVariable) continue;
      const wmes = this.rete.working_memory.filter(w => w instanceof FuzzyWME && w.fields[1] === attr).map(w => w as FuzzyWME);
      if(wmes.length) {
        const emptyGroupedWmes: {[id:string]: FuzzyWME[]} = {};
        function addToGroup(acc: {[id:string]: FuzzyWME[]}, cur: FuzzyWME): {[id:string]: FuzzyWME[]} {
          const id = cur.fields[0].toString();
          if(id in acc) {
            return {
              ...acc,
              [id]: [cur, ...acc[id]],
            }
          } else {
            return {
              ...acc,
              [id]: [cur],
            }
          }
        }
        const groupedWmes = wmes.reduce(addToGroup, emptyGroupedWmes);
        for (const id in groupedWmes) {
          const wmes = groupedWmes[id];
          this.trace && this.logger.log(`Defuzzifying ${wmes.map(w => w.toString()).join()}`);
          let sum = 0;
          for (const wme of wmes) {
            const μ = wme.μ;
            const fuzzyval = wme.fields[2].toString();
            const numericValue = fuzzyVariable!.computeValueForFuzzyMembershipValue(fuzzyval, μ);
            sum += numericValue;
          }
          const finalNumericValue = sum / wmes.length;
          const crispWmes = this.rete.working_memory.filter(w => w.fields[0] === id && w.fields[1] === attr && !Number.isNaN(parseFloat(w.fields[2])));
          if(crispWmes.length > 1) {
            this.logger.warn(`More than one crisp WME found for fuzzy variable ${attr}`);
          } else if(crispWmes.length) {
            for (const crispWme of crispWmes) {
              const crispVal = parseFloat(crispWme.fields[2]);
              if (Math.abs(crispVal - finalNumericValue) >= 1e-6) {
                this.retractWMEandJustifications(crispWme);
              }
            }
          }
          const added = this.rete.add(id, attr, finalNumericValue.toString());
          if (added) {
            this.trace && this.logger.log(`Added ${added.toString()}`);
            const wmeJustification: WMEJustification = {
              wme: added,
              justifications: [{
                wmes,
              }]
            };
            this.justifications.push(wmeJustification);
          }
        }
      }
    }
  }

  /** Logs every WME in working memory with its justifications (nothing when it is empty). */
  showKnowledgeBase() {
    if (this.justifications.length) {
      this.logger.log(`The working memory consists of ${this.justifications.length} WMEs`);
      for (const {wme, justifications: j} of this.justifications) {
        let jStrings = [];
        for (const justification of j) {
          if ('prod' in justification) {
            const productionJustification = justification as ProductionJustification;
            jStrings.push(`[${productionJustification.prod}:${productionJustification.token.toString()}]`);
          } else if('wmes' in justification) {
            const defuzzificationJustification = justification as DefuzzificationJustification;
            jStrings.push(`[Defuzzification of:${defuzzificationJustification.wmes.map(w => w.toString()).join()}]`);
          } else {
            jStrings.push('[Axiomatic]');
          }
        }
        this.logger.log(`${wme.toString()}: ${jStrings.join(',')}`);
      }
    }
  }

  // ---------------------------------------------------------------- retraction

  /**
   * Withdraws one axiomatic or defuzzification justification of `found`, removing the WME if
   * none is left. Does not run; see retract() for the full retract-and-recompute operation.
   */
  retractWMEandJustifications(found: WME): boolean {
    const foundJustification = this.justifications.find(j => j.wme === found);
    if (!foundJustification) {
      this.logger.warn(`No justification found for (${found.toString()} )`);
      return false;
    } else {
      const retractableJustification = foundJustification.justifications.find(jj => 'axiomatic' in jj || 'wmes' in jj);
      if (!retractableJustification) {
        this.logger.warn(`WME does not have an axiomatic or defuzzification justification and cannot be retracted`);
        return false;
      }
      foundJustification.justifications = foundJustification.justifications.filter(jj => jj !== retractableJustification);
      if (foundJustification.justifications.length === 0) {
        this.rete.removeWME(found);
        this.logger.log(`Retracted ${found.toString()}`);
        this.justifications = this.justifications.filter(j => j !== foundJustification);
      }
      return true;
    }
  }

  /**
   * Retracts the axiomatic (or defuzzification) justification of the WME (id attr val) and
   * computes the new stable state. Returns whether anything was retracted.
   */
  retract(id: string, attr: string, val: string): boolean {
    if (!this.withdraw(id, attr, val)) {
      return false;
    }
    this.run();
    this.runDefuzzification();
    return true;
  }

  /** As retract(), for knowledge bases with asynchronous actions. */
  async retractAsync(id: string, attr: string, val: string): Promise<boolean> {
    if (!this.withdraw(id, attr, val)) {
      return false;
    }
    await this.runAsync();
    this.runDefuzzification();
    return true;
  }

  /** retract() up to the run: finds the WME, withdraws its axiomatic or defuzzification support. */
  private withdraw(id: string, attr: string, val: string): boolean {
    const found = this.rete.working_memory.find(w => w.fields[0] === id && w.fields[1] === attr && w.fields[2] === val);
    if (!found) {
      this.logger.warn(`No WME found matching (${id} ${attr} ${val} )`);
      return false;
    }
    if(this.retractWMEandJustifications(found)) {
      this.runDefuzzification();
      return true;
    }
    return false;
  }

  // ---------------------------------------------------------------- explanation

  private explainWME(found: WME, indentation: string, visited: WME[]): string {
    if(visited.includes(found)) {
      let ret = (indentation) + '(*)\n';
      return ret;
    }
    const foundJustification = this.justifications.find(j => j.wme === found);
    if (!foundJustification) {
      const isFuzzified = this.rete.isFuzzyVariable(found.fields[1])
        ? this.rete.getFuzzyVariable(found.fields[1]).isFuzzyValue(found.fields[2])
        : undefined;
      if(isFuzzified === undefined) {
        this.logger.warn(`No justification found for (${found.toString()} )`);
        return '';
      } else {
        const crispWME = this.rete.working_memory.find(w =>
          !(w instanceof FuzzyWME) &&
          w.fields[0] === found.fields[0] &&
          w.fields[1] === found.fields[1]
        );
        if(!crispWME) {
          this.logger.warn(`No crisp WME found for (${found.toString()} )`);
          return '';
        }
        const linePrefix = (indentation) + '└';
        const line = linePrefix + `[Fuzzification of:]\n`;
        const line2 = (indentation) + ` └${crispWME.toString()}]\n`;
        const newVisited = [...visited, found];
        const s = this.explainWME(crispWME, indentation + '   ', newVisited);
        return line + line2 + s;
      }
    } else {
      let ret = '';
      const length = foundJustification.justifications.length;
      for (let i = 0; i < length; i++){
        const linePrefix = (indentation) + ((i < length - 1) ? '├' : '└');
        const jj = foundJustification.justifications[i];
        if ('axiomatic' in jj) {
          const line = linePrefix + '[Axiomatic]\n';
          ret += line;
        } else if('wmes' in jj) {
          const defuzzificationJustification = jj as DefuzzificationJustification;
          const newVisited = [...visited, found];
          ret += linePrefix + `[Defuzzification of:]\n`;
          const lengthInner = defuzzificationJustification.wmes.length;
          for (let iInner = 0; iInner < lengthInner; iInner++){
            const linePrefixInner = (indentation) + ((iInner < lengthInner - 1) ? '  ├' : '  └');
            const wme = defuzzificationJustification.wmes[iInner];
            ret += linePrefixInner + wme.toString() + '\n';
            const s = this.explainWME(wme, indentation + '    ', newVisited);
            ret += s;
          }
        } else {
          const pjj = jj as ProductionJustification;
          const newVisited = [...visited, found];
          ret += linePrefix + `[${pjj.prod}]\n`;
          const lengthInner = pjj.token.toArray().length;
          for (let iInner = 0; iInner < lengthInner; iInner++){
            const linePrefixInner = (indentation) + ((iInner < lengthInner - 1) ? '  ├' : '  └');
            const wme = pjj.token.toArray()[iInner];
            if (isNegationPlaceholder(wme)) {
              // rete-next's stand-in token element for a negated condition that has no match.
              ret += linePrefixInner + '(no match for a negated condition)\n';
              continue;
            }
            ret += linePrefixInner + wme.toString() + '\n';
            const s = this.explainWME(wme, indentation + '    ', newVisited);
            ret += s;
          }
        }
      }
      return ret;
    }
  }

  private static beautifyExplanation(s: string) {
    const lines = s.split('\n');
    let lineLocations: number[] = [];
    for (let i = lines.length - 1; i >= 0; i--) {
      const line = lines[i];
      const chars = line.split('');
      for (let i1 = 0; i1 < chars.length; i1++){
        const char = chars[i1];
        if(char === '└') {
          lineLocations.push(i1);
        } else if(lineLocations.includes(i1)) {
          if (char === ' ') {
            chars[i1] = '│';
          } else if(char !== '├') {
            lineLocations = lineLocations.filter(x => x !== i1);
            break;
          }
        }
      }
      lines[i] = chars.join('');
    }
    return lines.join('\n');
  }

  /** The justification tree of a WME in working memory (see rete.findWME), drawn as text. */
  explain(wme: WME): string {
    return Reasoner.beautifyExplanation(this.explainWME(wme, '', []));
  }

  // ---------------------------------------------------------------- schema description

  /** The `#schema` documentation, rendered for an LLM prompt. */
  schemaDescription() {
    let schemaDescr = '';
    for (let i = 0; i < Object.entries(this.patternsForAttributes).length; i++){
      const [attribute, patterns] = (Object.entries(this.patternsForAttributes))[i];
      let constraints: string;
      if(patterns.length === 1 && !patterns[0].id && !patterns[0].val) {
        constraints = `Unconstrained. ${patterns[0].description || ''}`;
      } else {
        constraints = '\n';
        if(patterns[0].id) {
          constraints += 'The subject can take values: ' + patterns.map(({id, description}) => id + (description ? ` [_ ${attribute} _ meaning: ${description}]` : '')).join(',');
        } else {
          constraints += 'The object can take values: ' + patterns.map(({val, description}) => val + (description ? ` [_ ${attribute} _ meaning: ${description}]` : '')).join(',');
        }
      }
      const attributeDescription = `${i + 1}. **\`${attribute}\`**: ${constraints}

`;
      schemaDescr += attributeDescription;
    }
    return schemaDescr;
  }

  // ---------------------------------------------------------------- session (de)serialization

  private static serializeJustification(j: Justification): SerializedJustification {
    if ('prod' in j) return {kind: 'prod', prod: j.prod, tokenWmes: j.token.toArray().map(w => w.toString())};
    if ('wmes' in j) return {kind: 'wmes', wmes: j.wmes.map(w => w.toString())};
    return {kind: 'axiomatic'};
  }

  /** The whole session (network plus this layer's state) as plain, JSON-serializable data. */
  exportSession(): SerializedSession {
    return {
      network: this.rete.exportNetwork(),
      justifications: this.justifications.map(j => ({
        wme: j.wme.toString(),
        justifications: j.justifications.map(Reasoner.serializeJustification),
      })),
      rhsAsserts: this.productions.map(p => p.rhsAssert ? p.rhsAssert.map(serializeCondition) : null),
      strata: this.strata.map(stratum => stratum.map(ps => this.productions.indexOf(ps))),
      queries: this.queries.map(q => ({lhs: q.lhs.map(serializeCondition), variables: q.variables})),
      patternsForAttributes: this.patternsForAttributes,
      schemaCheck: this.schemaCheck as boolean,
      fuzzyVariableKinds: this.fuzzyVariableKinds,
      fuzzyVariableRegistrations: (this.rete.fuzzyVariables as DeclaredFuzzyVariable[])
        .map(fv => ({name: fv.name, kind: fv.fuzzyVariableKind})),
      fuzzySystem: this.fuzzySystem instanceof MinMaxFuzzySystem ? 'min-max'
        : this.fuzzySystem instanceof MultiplicativeFuzzySystem ? 'multiplicative' : undefined,
      nonDeterministicFixpointPossible: this.nonDeterministicFixpointPossible,
    };
  }

  private deserializeJustification(sjj: SerializedJustification): Justification {
    if (sjj.kind === 'prod') {
      const prodNode = this.rete.productions.find(p => p.rhs === sjj.prod)!;
      // A token that has left the match set but whose removal has not been processed yet (left
      // behind by the stratified strategy, or cut off by the cycle limit) is only in oldItems.
      // Taking rete-next's restored object keeps run()'s identity match working for that removal.
      const matches = (t: Token) => t.toArray().map(w => w.toString()).join(' ') === sjj.tokenWmes.join(' ');
      const token = (prodNode.items.find(matches) ?? prodNode.oldItems.find(matches))!;
      return {prod: sjj.prod, token};
    }
    if (sjj.kind === 'wmes') {
      return {wmes: sjj.wmes.map(s => this.rete.working_memory.find(w => w.toString() === s) as FuzzyWME)};
    }
    return {axiomatic: true};
  }

  /** Restores a session from exportSession()'s output, into a freshly constructed Reasoner. */
  importSession(session: SerializedSession) {
    this.fuzzyVariableKinds.push(...session.fuzzyVariableKinds);
    for (const reg of session.fuzzyVariableRegistrations) {
      this.rete.addFuzzyVariable(new DeclaredFuzzyVariable(reg.name, reg.kind));
    }
    if (session.fuzzySystem === 'min-max') this.fuzzySystem = new MinMaxFuzzySystem();
    else if (session.fuzzySystem === 'multiplicative') this.fuzzySystem = new MultiplicativeFuzzySystem();

    this.rete.restoreNetwork(session.network); // structure + content, no WME replay

    for (let i = 0; i < this.rete.productions.length; i++) {
      this.productions.push({
        production: this.rete.productions[i],
        rhsAssert: session.rhsAsserts[i] ? session.rhsAsserts[i]!.map(deserializeCondition) : undefined,
      });
    }
    this.strata = session.strata.map(idxArr => idxArr.map(i => this.productions[i]));
    this.stratumBeingRead = this.strata.length - 1;
    this.queries.push(...session.queries.map(q => ({lhs: q.lhs.map(deserializeCondition), variables: q.variables})));
    Object.assign(this.patternsForAttributes, session.patternsForAttributes);
    this.schemaCheck = session.schemaCheck;
    this.nonDeterministicFixpointPossible = session.nonDeterministicFixpointPossible;

    this.justifications = session.justifications.map(sj => ({
      wme: this.rete.working_memory.find(w => w.toString() === sj.wme)!,
      justifications: sj.justifications.map(sjj => this.deserializeJustification(sjj)),
    }));
  }
}
