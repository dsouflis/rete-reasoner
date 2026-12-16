// Fuzzy-inference building blocks used by the reasoner: membership functions, declared fuzzy
// variables (rete-next's FuzzyVariable), and the two fuzzy systems selectable with `#fuzzy system`.
import {FuzzySystem, FuzzyVariable} from 'rete-next/index';

export interface FuzzyValDefinition {
  name: string,
  a: number,
  c: number,
}

export interface FuzzyVariableKind {
  name: string,
  definitions: FuzzyValDefinition[],
}

export function sigmoid(a: number, c: number, val: number) {
  return 1 / (1 + Math.exp(-a * (val - c)));
}

export function inverse_sigmoid(a: number, c: number, y: number) {
  return c - (Math.log(1/y - 1))/a;
}

export class DeclaredFuzzyVariable implements FuzzyVariable {
  constructor(public name: string, public fuzzyVariableKind: FuzzyVariableKind) {
  }

  getName(): string {
    return this.name;
  }

  computeMembershipValueForFuzzyValue(fuzzyValue: string, val: number): number {
    const fuzzyValueDefinition = this.getFuzzyValue(fuzzyValue);
    if(fuzzyValueDefinition) {
      return sigmoid(fuzzyValueDefinition.a, fuzzyValueDefinition.c, val);
    }
    return 0;
  }

  computeValueForFuzzyMembershipValue(fuzzyValue: string, μ: number): number {
    const fuzzyValueDefinition = this.getFuzzyValue(fuzzyValue);
    if(fuzzyValueDefinition) {
      return inverse_sigmoid(fuzzyValueDefinition.a, fuzzyValueDefinition.c, μ);
    }
    return 0;
  }

  isFuzzyValue(fuzzyValue: string): boolean {
    return !!this.getFuzzyValue(fuzzyValue);
  }

  private getFuzzyValue(fuzzyValue: string) {
    return this.fuzzyVariableKind.definitions.find(x => x.name === fuzzyValue);
  }
}

export class MinMaxFuzzySystem implements FuzzySystem {
  computeConjunction(...μs: number[]): number {
    return Math.min(...μs);
  }

  computeDisjunction(...μs: number[]): number {
    return Math.max(...μs);
  }
}

export class MultiplicativeFuzzySystem implements FuzzySystem {
  computeConjunction(...μs: number[]): number {
    return μs.reduce((x,y) => x * y, 1);
  }

  computeDisjunction(...μs: number[]): number {
    //x0 + x1 + ... xn - x0*x1*x[n-1] - ... + ... - ... up to x0*x1*xn
    const number_complements = μs.map(x => 1 - x);
    const product = number_complements.reduce((x, y) => x * y, 1);
    return 1 - product;
  }
}
