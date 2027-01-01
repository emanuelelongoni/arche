// What a prime number sees of integers, of the hours on a clock and of a small matrix.
import { gcd, upTo } from "../ring-quotient/integers.ts";

export const FEW = [2, 3, 5, 7, 11, 13];
export const primesOf = (n: number) => upTo(Math.abs(n) + 1).filter((p) => p > 1 && n && n % p === 0 && upTo(p).every((d) => d < 2 || p % d));
/** The largest power of p that divides n. For p = 0, the point where everything but 0 may be a denominator, it is 1. */
export const partAt = (n: number, p: number): number => (p && n % p === 0 ? p * partAt(n / p, p) : 1);
/** The least r > 0 for which rx is a multiple of k. */
export const worker = (x: number, k: number) => k / gcd(k, x);

export const minors = ([a, b, c, d, e, f]: number[]) => [a * e - b * d, a * f - c * d, b * f - c * e];
/** The rank of a matrix with two rows and three columns, over the fractions (p = 0) or modulo p. */
export function rank(m: number[], p = 0) {
  const some = (o: number[]) => o.some((v) => (p ? v % p : v));
  return some(minors(m)) ? 2 : some(m) ? 1 : 0;
}

/** The numbers on the diagonal of a matrix with the rank `real`, and the ranks r modulo 2, 3 and 5: [how often, which number]. */
export function diagonal(r: number[], real: number): [number, number][] {
  const out: [number, number][] = [];
  for (let i = 1; i <= real; i++) {
    const v = [2, 3, 5].reduce((w, p, k) => (i > r[k] ? w * p : w), 1);
    if (out.at(-1)?.[1] === v) out.at(-1)![0]++;
    else out.push([1, v]);
  }
  return out;
}
