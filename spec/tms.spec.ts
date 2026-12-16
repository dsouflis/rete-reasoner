import {expect} from 'chai';
import {withoutProductionJustification} from '../src/tms';

describe('withoutProductionJustification', () => {
  const tokenA = {id: 'A'};
  const tokenB = {id: 'B'};
  const fuzzyWmes = {wmes: []};

  it('removes only the justification matching both production and token', () => {
    const js = [{prod: 'p1', token: tokenA}, {prod: 'p1', token: tokenB}];
    expect(withoutProductionJustification(js, 'p1', tokenA)).to.deep.equal([{prod: 'p1', token: tokenB}]);
  });

  it("keeps other productions' justifications", () => {
    const js = [{prod: 'p1', token: tokenA}, {prod: 'p2', token: tokenB}];
    const left = withoutProductionJustification(js, 'p1', tokenA);
    expect(left).to.have.length(1);
    expect(left[0]).to.equal(js[1]);
  });

  it('keeps another production justified by the same token object', () => {
    const js = [{prod: 'p1', token: tokenA}, {prod: 'p2', token: tokenA}];
    const left = withoutProductionJustification(js, 'p1', tokenA);
    expect(left).to.have.length(1);
    expect(left[0]).to.equal(js[1]);
  });

  it('keeps axiomatic and defuzzification justifications', () => {
    const js = [{axiomatic: true}, fuzzyWmes, {prod: 'p1', token: tokenA}];
    const left = withoutProductionJustification<object, object>(js, 'p1', tokenA);
    expect(left).to.have.length(2);
    expect(left[0]).to.equal(js[0]);
    expect(left[1]).to.equal(js[1]);
  });

  it('returns everything when nothing matches', () => {
    const js = [{axiomatic: true}, {prod: 'p2', token: tokenA}];
    expect(withoutProductionJustification<object, object>(js, 'p1', tokenA)).to.have.length(2);
  });
});
