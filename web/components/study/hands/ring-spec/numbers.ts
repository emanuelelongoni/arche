// Prime divisors, and polynomials with whole coefficients modulo a prime number.
import { isPrime, mod, primesTo } from "../ring-quadratic/ring.ts";

export type Poly = { name: string; c: number[] };
/** The value at x. The coefficients begin with the constant one. */
export const at = (c: number[], x: number) => c.reduceRight((v, k) => v * x + k, 0);
export const atModulo = (c: number[], x: number, p: number) => c.reduceRight((v, k) => mod(v * x + k, p), 0);
export const roots = (c: number[], p: number) => Array.from({ length: p }, (_, x) => x).filter((x) => atModulo(c, x, p) === 0);
/** The prime divisors of n ≠ 0 with their exponents. */
export function factors(n: number) {
  const out: [number, number][] = [];
  let m = Math.abs(n);
  for (let p = 2; p * p <= m; p++) {
    let e = 0;
    while (m % p === 0) [m, e] = [m / p, e + 1];
    if (e) out.push([p, e]);
  }
  if (m > 1) out.push([m, 1]);
  return out;
}
/** How the points of ℤ[X]/(X² − d) lie over p: one that is a double root, two, or one with a field of p² elements. */
export const over = (d: number, p: number): "double" | "two" | "field" => (roots([-d, 0, 1], p).length === 2 ? "two" : roots([-d, 0, 1], p).length ? "double" : "field");
export { isPrime, primesTo };
