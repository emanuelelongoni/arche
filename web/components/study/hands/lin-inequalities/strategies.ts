/** Games with two choices on each side. The numbers are what the side of the rows gets from the side of the columns. All exact. */
import { gcd } from "../numbers.ts";

export type Q = { n: number; d: number };
export type Game = [[number, number], [number, number]];

export const quo = (n: number, d: number): Q => {
  const g = gcd(n, d) * Math.sign(d) || 1;
  return { n: n / g + 0, d: d / g };
};
export const num = (q: Q) => q.n / q.d;
/** s·x + (1 − s)·y */
export const mix = (s: Q, x: number, y: number) => quo(s.n * x + (s.d - s.n) * y, s.d);
const less = (p: Q, q: Q) => p.n * q.d < q.n * p.d;

/** What the first side gets on average with the share p of its first row, against each of the two columns. */
export const against = (g: Game, p: Q): [Q, Q] => [mix(p, g[0][0], g[1][0]), mix(p, g[0][1], g[1][1])];
/** What the second side pays on average with the share q of its first column, against each of the two rows. */
export const pays = (g: Game, q: Q): [Q, Q] => [mix(q, g[0][0], g[0][1]), mix(q, g[1][0], g[1][1])];
export const least = ([x, y]: [Q, Q]) => (less(y, x) ? y : x);
export const most = ([x, y]: [Q, Q]) => (less(x, y) ? y : x);

/** Shares p and q with which both sides do as well as possible, the value, and whether chance is needed for it. */
export function solve(g: Game): { p: Q; q: Q; v: Q; open: boolean } {
  const [[a, b], [c, d]] = g;
  const [one, zero] = [quo(1, 1), quo(0, 1)];
  const low = Math.max(Math.min(a, b), Math.min(c, d));
  const high = Math.min(Math.max(a, c), Math.max(b, d));
  if (low === high) return { p: Math.min(a, b) === low ? one : zero, q: Math.max(a, c) === low ? one : zero, v: quo(low, 1), open: true };
  const e = a + d - b - c;
  return { p: quo(d - c, e), q: quo(d - b, e), v: quo(a * d - b * c, e), open: false };
}
