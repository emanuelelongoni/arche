export const PERMS = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [2, 1, 0], [0, 2, 1]] as const;
/** The corners of the triangle of the lists with the sum one, at the distance 1.5 from its centre. */
const R = 1.5;
export const CORNERS = [90, 210, 330].map((d) => [R * Math.cos((d * Math.PI) / 180), R * Math.sin((d * Math.PI) / 180)] as [number, number]);
/** A point of the plane "sum = 1" as a list, and back. */
export const list = (p: readonly number[]) => CORNERS.map((c) => 1 / 3 + ((2 / 3) * (p[0] * c[0] + p[1] * c[1])) / R ** 2);
export const spot = (u: readonly number[]): [number, number] => [0, 1].map((k) => u.reduce((s, a, i) => s + a * CORNERS[i][k], 0)) as [number, number];
/** The list whose entry number i has moved to the place s[i]. */
export const move = <T,>(s: readonly number[], u: readonly T[]) => {
  const v = [...u];
  s.forEach((to, i) => (v[to] = u[i]));
  return v;
};
/** All lists of n numbers modulo p with the sum one. */
export function lists(n: number, p: number): number[][] {
  const all = Array.from({ length: p ** n }, (_, k) => Array.from({ length: n }, (_, i) => Math.floor(k / p ** (n - 1 - i)) % p));
  return all.filter((u) => u.reduce((a, b) => a + b, 0) % p === 1);
}
export const kin = (u: readonly number[], v: readonly number[]) => String([...u].sort()) === String([...v].sort());

export const RENAMINGS = ["all", "turns and flips", "turns", "none"] as const;
export type Renaming = (typeof RENAMINGS)[number];
/** Equal names of two pairs of towns mean that a renaming carries one pair to the other. */
export function pair(kind: Renaming, n: number, i: number, j: number) {
  const d = (j - i + n) % n;
  return kind === "all" ? Math.min(d, 1) : kind === "turns" ? d : kind === "none" ? i * n + j : Math.min(d, n - d);
}
export const free = (kind: Renaming, n: number) => new Set(Array.from({ length: n * n }, (_, k) => pair(kind, n, Math.floor(k / n), k % n))).size;

/** What a permutation does to the lists with the sum zero, in the basis (1, -1, 0), (0, 1, -1), as (a, b, c, d) for the rows ab and cd. */
export function plane(s: readonly number[]) {
  const [x, y] = [move(s, [1, -1, 0]), move(s, [0, 1, -1])];
  return [x[0], y[0], -x[2], -y[2]];
}
export const sign = (s: readonly number[]) => (PERMS.findIndex((p) => String(p) === String(s)) < 3 ? 1 : -1);
/** The three blocks of a sum of permutations: two numbers and the four entries of a matrix. */
export function blocks(a: readonly number[]) {
  const add = (f: (s: readonly number[]) => number) => PERMS.reduce((t, s, i) => t + a[i] * f(s), 0);
  return { one: add(() => 1), other: add(sign), big: [0, 1, 2, 3].map((k) => add((s) => plane(s)[k])) };
}

export const LONG = [
  { name: "back and forth", f: (n: number) => (n % 2 ? -1 : 1) },
  { name: "positive, with an odd number of binary digits", f: (n: number) => (n > 0 && n.toString(2).length % 2 ? 1 : 0) },
  { name: "the number itself", f: (n: number) => n },
];
export const average = (f: (n: number) => number, from: number, long: number) => Array.from({ length: long }, (_, i) => f(from + i)).reduce((a, b) => a + b, 0) / long;
