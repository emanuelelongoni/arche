/** Points of the circle as parts of a whole turn, n/d. */
export type Part = { n: number; d: number };

/** All points b with b^(2^k) in the list: each halving puts two points above each one. */
export const above = (points: readonly Part[], k: number): Part[] =>
  points.flatMap(({ n, d }) => Array.from({ length: 2 ** k }, (_, i) => ({ n: n + i * d, d: d * 2 ** k })));

/** An ideal whose common zeros are these points of the circle, once each, has a single generator exactly if their number is even. */
export const single = (count: number) => count % 2 === 0;
