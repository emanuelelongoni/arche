// Contents of polynomials with integer coefficients, and what a product does to them. Coefficients with the constant term first.

import { content, degree, divide, factor, isPrime, reduce, at, type Poly } from "../ring-factoring/polynomials.ts";

/** a : b in lowest terms, in plain text. */
export function ratio(a: number, b: number) {
  const g = content([a, b]) || 1;
  const [n, d] = [Math.abs(a) / g, Math.abs(b) / g];
  return `${a && a < 0 !== b < 0 ? "−" : ""}${n}${d > 1 ? `⁄${d}` : ""}`;
}
/** The first place, seen from the highest power, whose coefficient m does not divide; −1 if there is none. */
export const highest = (f: Poly, m: number) => f.findLastIndex((c) => c % m !== 0);
export const primesOf = (n: number) => {
  const out: number[] = [];
  for (let p = 2; n > 1; p++) while (n % p === 0) [n, out[out.length]] = [n / p, p];
  return out;
};
/** The irreducible factors among the polynomials with integer coefficients, for f ≠ 0 with a positive leading coefficient: numbers and polynomials. */
export function split(f: Poly): { numbers: number[]; polys: Poly[] } {
  const c = content(f);
  const go = (g: Poly): Poly[] => {
    if (degree(g) < 1) return [];
    const h = factor(g);
    return h ? [...go(h), ...go(divide(g, h)!)] : [g];
  };
  return { numbers: primesOf(c), polys: go(f.map((x) => x / c)) };
}
/** The zeros modulo p. */
export const zerosModulo = (f: Poly, p: number) => Array.from({ length: p }, (_, x) => x).filter((x) => ((at(reduce(f, p), x) % p) + p) % p === 0);
export { content, degree, divide, isPrime };
