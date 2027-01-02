import { QQ, columns, mod, q, solve, type Q } from "../lin-shared/exact.ts";

/** The first n terms of the list that begins with x, y, where each further term is the sum of the two before it. */
export function good(x: number, y: number, n = 10) {
  const a = [x, y];
  while (a.length < n) a.push(a.at(-1)! + a.at(-2)!);
  return a.slice(0, n);
}
export const sum = (a: number[]) => a.reduce((s, v) => s + v, 0);

export type Start = [number, number];
/** How often one takes the lists that begin with s and with t to get the one that begins with own, or null if no way leads there. */
export const parts = (s: Start, t: Start, own: Start): Q[] | null => solve(QQ, columns([s, t].map((v) => v.map((n) => q(n))), 2), own.map((n) => q(n))).x ?? null;

/** Prime numbers p for which the equation λ² = λ + 1 has two solutions among the remainders by p, and these solutions. */
export const PRIMES = [
  { p: 11, roots: [4, 8] },
  { p: 19, roots: [5, 15] },
  { p: 29, roots: [6, 24] },
];
/** The powers 1, λ, λ², … times c, as remainders by p. */
export function powers(l: number, c: number, p: number, n: number) {
  const a = [mod(c, p)];
  while (a.length < n) a.push(mod(a.at(-1)! * l, p));
  return a;
}
/** The numbers with which the two lists of powers make the list that begins with x, y. */
export function byPowers(p: number, [k, l]: number[], x: number, y: number): [number, number] {
  const all = Array.from({ length: p }, (_, i) => i);
  const b = all.find((c) => mod(c * (l - k) - (y - k * x), p) === 0)!;
  return [mod(x - b, p), b];
}
/** After how many steps the powers of λ are at 1 again. */
export const period = (l: number, p: number) => powers(l, 1, p, p).indexOf(1, 1);
