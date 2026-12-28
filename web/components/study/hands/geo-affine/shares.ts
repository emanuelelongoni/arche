// The loaf: shares of three people, in twelfths. The clock: equal shares modulo M.
import { gcd } from "../numbers.ts";

export type Shares = [number, number, number];
/** Renamings of the three people, as lists: person i gets the share of person g[i]. */
const [ID, SWAP, TURN, BACK] = [[0, 1, 2], [1, 0, 2], [2, 0, 1], [1, 2, 0]];
export const GROUPS = [
  { name: "nobody", all: [ID] },
  { name: "x and y exchanged", all: [ID, SWAP] },
  { name: "all three turned round", all: [ID, TURN, BACK] },
  { name: "all renamings", all: [ID, TURN, BACK, SWAP, [0, 2, 1], [2, 1, 0]] },
];
export const rename = (g: number[], s: Shares) => g.map((i) => s[i]) as Shares;
/** The average of the images, as numerators over 12 times the number of renamings. */
export const total = (all: number[][], s: Shares) => all.map((g) => rename(g, s)).reduce((a, b) => a.map((v, i) => v + b[i]) as Shares);
export const distinct = (all: number[][], s: Shares) => new Set(all.map((g) => rename(g, s).join())).size;

/** The sums that N equal shares can have on a clock with M hours: the multiples of the greatest common divisor. */
export const sums = (N: number, M: number) => {
  const g = gcd(N, M);
  return Array.from({ length: M / g }, (_, i) => i * g);
};
