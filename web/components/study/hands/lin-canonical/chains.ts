// Nilpotent operators as lists of chains, and what their ranks say.
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

/** The rank of the k-th power for chains of the given lengths. */
export const left = (lengths: number[], k: number) => lengths.reduce((s, l) => s + Math.max(0, l - k), 0);
/** How much the first, the second, … push loses. */
export const losses = (ranks: number[]) => ranks.slice(1).map((r, i) => ranks[i] - r);
/** The lengths of the chains, longest first, if the j-th loss counts the chains with at least j members. */
export const fromLosses = (c: number[]) => upTo(Math.max(0, c[0])).map((i) => c.filter((x) => x > i).length);
/** The longest chains first, two and two: what a square root has to join. A chain without a partner has the partner 0. */
export function pairs(lengths: number[]) {
  const l = lengths.filter(Boolean).sort((a, b) => b - a);
  if (l.length % 2) l.push(0);
  return upTo(l.length / 2).map((i) => ({ long: l[2 * i], short: l[2 * i + 1], fits: l[2 * i] - l[2 * i + 1] < 2 }));
}
/** The first j for which the j-th and the next loss are the same odd number, counted from 1. */
export const oddTwice = (c: number[]) => c.findIndex((x, i) => x % 2 === 1 && c[i + 1] === x) + 1;
