// Continued fractions and digits to the left, for the tools about digits. No React here.
import { gcd, mod, upTo } from "../nt-division/whole.ts";

/** The columns p and q of the table for a list of digits, without the two columns that stand before it. */
export function table(digits: number[]) {
  let [p, q, u, v] = [1, 0, 0, 1];
  return digits.map((a) => {
    [p, q, u, v] = [a * p + u, a * q + v, p, q];
    return { p, q };
  });
}
/** The second name of a fraction: the last digit c becomes c − 1, 1. Only for a name whose last digit is at least 2, or a single digit. */
export const second = (d: number[]) => [...d.slice(0, -1), d.at(-1)! - 1, 1];

/** The integer x from 0 to g^n − 1 with ax = b modulo g^n, for a that is coprime to g. */
export function divide(a: number, b: number, g: number, n: number) {
  let x = 0n;
  let place = 1n;
  const [A, B, G] = [BigInt(a), BigInt(b), BigInt(g)];
  const out: number[] = [];
  for (let i = 0; i < n; i++) {
    const rest = (B - A * x) / place; // exact: ax = b modulo g^i
    const t = upTo(g).find((t) => (A * BigInt(t) - rest) % G === 0n)!;
    out.push(t);
    x += BigInt(t) * place;
    place *= G;
  }
  return { digits: out, x };
}
/** Where the digits begin to repeat, and how long the block is. It must begin in the first third and repeat to the end, so that a few equal digits at the end are no period. */
export function period(d: number[]) {
  for (let l = 1; l <= d.length / 3; l++) for (let s = 0; s <= d.length / 3; s++) if (d.slice(s, d.length - l).every((v, i) => v === d[s + i + l])) return { start: s, length: l };
  return null;
}
export const lowest = (a: number, b: number) => ({ a: a / gcd(a, b), b: b / gcd(a, b) });

export type Root = { r: number; lives: boolean; parent: number | null };
/** The roots of x² = c modulo p, p², …, p^n: for each, whether a root modulo the next power continues it. */
export function roots(c: number, p: number, n: number) {
  const levels: number[][] = [];
  let now = upTo(p).filter((x) => mod(x * x - c, p) === 0);
  for (let i = 1, m = p; i <= n + 1; i++) {
    levels.push(now);
    const next = m * p;
    now = now.flatMap((r) => upTo(p).map((t) => r + t * m)).filter((x) => mod(x * x - c, next) === 0);
    m = next;
  }
  return levels.slice(0, n).map((l, i) => l.map((r): Root => ({ r, parent: i ? r % p ** i : null, lives: levels[i + 1].some((s) => s % p ** (i + 1) === r) })));
}
/** How often p divides n. Infinity for 0. */
export function times(n: number, p: number) {
  if (!n) return Infinity;
  let v = 0;
  while (n % p === 0) [n, v] = [n / p, v + 1];
  return v;
}
/** Whether an integer is a square among the p-adic numbers, by the theorem on squares. */
export function square(c: number, p: number) {
  if (!c) return true;
  const v = times(c, p);
  const u = c / p ** v;
  return v % 2 === 0 && (p === 2 ? mod(u, 8) === 1 : upTo(p).some((x) => x > 0 && mod(x * x - u, p) === 0));
}
/** The start a for x² = c: how often p divides the value and the slope, and what Hensel's lemma says. */
export function start(a: number, c: number, p: number) {
  const [m, s] = [times(a * a - c, p), times(2 * a, p)];
  return { m, s, good: m > 2 * s, right: m - s };
}
