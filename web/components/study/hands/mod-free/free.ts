// Bases of the pairs of integers, relations between two integers, patterns of even and odd, and the ring of the hotel.
import { euclid, gcd, upTo } from "../ring-quotient/integers.ts";

export type Pair = [number, number];
export const det = ([a, c]: Pair, [b, d]: Pair) => a * d - b * c;
/** The numerators of Cramer's rule: if pu + qv = w, they are p and q times the determinant. */
export const names = (u: Pair, v: Pair, w: Pair): Pair => [det(w, v), det(u, w)];

/** Whether w is a combination of u and v with integer coefficients. */
export function payable(u: Pair, v: Pair, w: Pair) {
  const D = det(u, v);
  if (D) return names(u, v, w).every((k) => k % D === 0);
  const [x, y] = u[0] || u[1] ? u : v;
  const h = gcd(x, y);
  if (!h) return !w[0] && !w[1];
  // Both coins lie on the line of a shortest pair e of integers other than (0, 0). What is paid are the multiples of gcd(r, s) · e, where u = re and v = se.
  const along = ([a, b]: Pair) => (x ? (a * h) / x : (b * h) / y);
  return det([x, y], w) === 0 && along(w) % gcd(along(u), along(v)) === 0;
}

/** Let a, b ≥ 1, u, v be integers and g = gcd(a, b). Is there a linear map from gℤ to ℤ with a ↦ u and b ↦ v? Its value at g, or null. */
export function onCoins(a: number, b: number, u: number, v: number) {
  const [g, s, t] = euclid(a, b);
  return (b / g) * u === (a / g) * v ? s * u + t * v : null;
}

/** For two pairs of determinant 0: u = re and v = se with e a shortest pair of integers other than (0, 0) on their line, and h = gcd(r, s). What is paid are the multiples of he, and `zero` pays (0, 0). null if both pairs are (0, 0). */
export function onLine(u: Pair, v: Pair): { e: Pair; r: number; s: number; h: number; step: Pair; zero: Pair } | null {
  const [x, y] = u[0] || u[1] ? u : v;
  const k = gcd(x, y);
  if (!k) return null;
  const along = ([a, b]: Pair) => (x ? (a * k) / x : (b * k) / y);
  const [r, s] = [along(u), along(v)];
  const h = gcd(r, s);
  return { e: [x / k, y / k], r: r || 0, s: s || 0, h, step: [(h * x) / k, (h * y) / k], zero: [s / h || 0, -r / h || 0] };
}

/** The patterns of even and odd, as numbers from 0 to 7, that combinations of the given triples show. */
export function patterns(rows: number[][]) {
  const bits = rows.map((r) => r.reduce((s, x, i) => s + (x % 2 ? 4 >> i : 0), 0));
  return [...new Set(upTo(2 ** rows.length).map((c) => bits.reduce((s, b, i) => (c & (1 << i) ? s ^ b : s), 0)))].sort((a, b) => a - b);
}

/** Where a word in s, t, p, q sends the room i, the letter on the right first. null is the zero vector. */
export const room = (word: string, i: number): number | null =>
  [...word].reduceRight<number | null>((r, l) => (r === null ? null : l === "s" ? 2 * r : l === "t" ? 2 * r + 1 : r % 2 === (l === "p" ? 0 : 1) ? (r - (r % 2)) / 2 : null), i);
/** The first room whose guest a word that cannot be shortened does not send to the zero vector: p asks for the digit 0, q for 1. */
export const survivor = (word: string) => [...word].reverse().filter((l) => l === "p" || l === "q").reduce((s, l, i) => s + (l === "q" ? 2 ** i : 0), 0);
/** The word without ps = qt = 1, or null if pt = 0 or qs = 0 occurs at some stage. */
export function shorter(word: string): string | null {
  const m = /[pq][st]/.exec(word);
  if (!m) return word;
  return m[0] === "ps" || m[0] === "qt" ? shorter(word.slice(0, m.index) + word.slice(m.index + 2)) : null;
}
