// Pure helpers for the justification-based truth maintenance system in index.ts.
// Kept free of module-level state (and of rete-next types) so they can be unit-tested
// without running the CLI, which index.ts does at import time.

/**
 * Returns the justifications that remain after one production's support via one token
 * is withdrawn (because that token left the production's match set).
 *
 * Only the justification that matches BOTH `prod` and `token` is removed. Every other
 * justification survives: other tokens of the same production, other productions,
 * axiomatic and defuzzification justifications. A WME with independent support must
 * stay in working memory when just one of its supports goes away.
 */
export function withoutProductionJustification<J extends object, T>(
  justifications: J[],
  prod: string,
  token: T,
): J[] {
  return justifications.filter(jj => !(
    'prod' in jj
    && (jj as { prod: unknown }).prod === prod
    && 'token' in jj
    && (jj as { token: unknown }).token === token
  ));
}
