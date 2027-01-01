// A function on ten pieces of the length 1, given by its values, added up in three ways.
export type Coins = number[];
export const total = (c: Coins) => c.reduce((a, b) => a + b, 0);
/** Each value that occurs, with the length on which it does, the largest first. */
export const sorted = (c: Coins) => [...new Set(c)].sort((a, b) => b - a).map((value) => ({ value, length: c.filter((x) => x === value).length }));
/** For t between k and k + 1 the length of the set where the function is larger than t, for k = 0, 1, …, top − 1. */
export const layers = (c: Coins, top: number) => Array.from({ length: top }, (_, k) => c.filter((x) => x > k).length);
/** The same values at other places. */
export const mixed = (c: Coins) => c.map((_, i) => c[(3 * i + 1) % c.length]);

/** Functions f₁ ≤ f₂ ≤ … on the numbers from 0 to 1, without 0, their limit, and a simple function under the limit. */
export interface Growing {
  name: string;
  of: (n: number, x: number) => number;
  limit: (x: number) => number;
  /** From left to right: up to which place, and which value. */
  simple: { to: number; value: number }[];
  /** The area of the function number n. */
  area: (n: number) => number;
    /** Where the graph of the function number n has a corner. */
  corner?: (n: number) => number;
  /** The set where the function number n is at least c times the simple one goes from here to 1. If this is 1, it is empty or only the point 1. */
  since: (n: number, c: number) => number;
}
export const GROWING: Growing[] = [
  { name: "all points alike", of: (n) => 1 - 1 / n, limit: () => 1, simple: [{ to: 1, value: 1 }], area: (n) => 1 - 1 / n, since: (n, c) => (1 - 1 / n >= c - 1e-12 ? 0 : 1) },
  { name: "slowly near 0", of: (n, x) => Math.min(1, n * x), limit: () => 1, simple: [{ to: 1, value: 1 }], area: (n) => 1 - 1 / (2 * n), corner: (n) => 1 / n, since: (n, c) => c / n },
  {
    name: "a root without a bound",
    of: (n, x) => Math.min(n, 1 / Math.sqrt(x)),
    limit: (x) => 1 / Math.sqrt(x),
    simple: [{ to: 1 / 16, value: 4 }, { to: 1 / 4, value: 2 }, { to: 1, value: 1 }],
        area: (n) => 2 - 1 / n,
    corner: (n) => 1 / (n * n),
    since: (n, c) => (n >= 4 * c ? 0 : n >= 2 * c ? 1 / 16 : n >= c ? 1 / 4 : 1),
  },
];
/** The area of c times the simple function, over the numbers from `from` to 1. */
export const under = (g: Growing, c: number, from: number) => g.simple.reduce((s, { to, value }, i) => s + c * value * Math.max(0, to - Math.max(from, i ? g.simple[i - 1].to : 0)), 0);
