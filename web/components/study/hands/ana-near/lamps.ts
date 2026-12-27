// Lamps 1, 2, 3, … beside a road, with the distance |1/m - 1/n|, and what the horizon can get.

export interface Rule {
  name: string;
  f: (n: number) => number;
  /** The limit, or null. */
  limit: number | null;
}
export const RULES: Rule[] = [
  { name: "all bright", f: () => 1, limit: 1 },
  { name: "bright and dark in turn", f: (n) => n % 2, limit: null },
  { name: "every tenth bright", f: (n) => (n % 10 ? 0 : 1), limit: null },
  { name: "fainter and fainter", f: (n) => 1 / n, limit: 0 },
  { name: "a slow wave", f: (n) => (1 + Math.cos(Math.PI * Math.log2(n))) / 2, limit: null },
];
/** The first lamps are as the reader wants them, and then comes the rule. */
export const bright = (first: number[], rule: Rule, n: number) => first[n - 1] ?? rule.f(n);

export interface Walk {
  name: string;
  /** The nth lamp of the walk. */
  at: (n: number) => number;
  /** 1 / the lamp in the limit: 0 for the horizon, null if the walk does not settle. */
  goal: (k: number) => number | null;
}
export const WALKS: Walk[] = [
  { name: "1, 2, 3, 4, …", at: (n) => n, goal: () => 0 },
  { name: "2, 4, 6, 8, …", at: (n) => 2 * n, goal: () => 0 },
  { name: "1, 4, 9, 16, …", at: (n) => n * n, goal: () => 0 },
];
/** Stay at lamp k; go to and fro between 1 and k. */
export const stay = (k: number): Walk => ({ name: `stay at ${k}`, at: () => k, goal: () => 1 / k });
export const fro = (k: number): Walk => ({ name: `1, ${k}, 1, ${k}, …`, at: (n) => (n % 2 ? 1 : k), goal: () => (k === 1 ? 1 : null) });
export const all = (k: number) => [...WALKS, stay(k), fro(k)];
