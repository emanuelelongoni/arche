// Matrices with E² = E over the remainders modulo 30, with a prescribed rank at 2, at 3 and at 5.
import { mod } from "../ring-quadratic/ring.ts";

export type Two = [number, number, number, number];
const M = 30;
/** 1 modulo one of the three prime numbers and 0 modulo the others. */
const UNIT: Record<number, number> = { 2: 15, 3: 10, 5: 6 };
export const PRIMES = [2, 3, 5] as const;
/** The number that is 1 modulo those prime numbers at which `yes` holds, and 0 modulo the others. */
export const idempotent = (yes: (i: number) => boolean) => mod(PRIMES.reduce((s, p, i) => s + (yes(i) ? UNIT[p] : 0), 0), M);
export const mul = ([a, b, c, d]: Two, [e, f, g, h]: Two): Two => [mod(a * e + b * g, M), mod(a * f + b * h, M), mod(c * e + d * g, M), mod(c * f + d * h, M)];
/** Diagonal in the basis (2, 1), (1, 1): the first entry is 1 where the rank is at least 1, the second where it is 2. */
export function matrix(ranks: number[]): Two {
  const diagonal: Two = [idempotent((i) => ranks[i] >= 1), 0, 0, idempotent((i) => ranks[i] >= 2)];
  return mul(mul([2, 1, 1, 1], diagonal), [1, -1, -1, 2]);
}
/** The coefficients of det(1 + (T − 1)E). */
export function coefficients([a, b, c, d]: Two) {
  const [trace, det] = [a + d, a * d - b * c];
  return [mod(1 - trace + det, M), mod(trace - 2 * det, M), mod(det, M)];
}
export const rankAt = ([a, b, c, d]: Two, p: number) => ([a, b, c, d].every((x) => x % p === 0) ? 0 : mod(a * d - b * c, p) ? 2 : 1);
