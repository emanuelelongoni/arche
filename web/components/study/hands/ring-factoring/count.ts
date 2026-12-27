// Splitting with a solution h of aᵖ = a.
import { common, degree, type Poly } from "./polynomials.ts";

export { common, cycles, degree, derivative, factorsModulo, fixed, inBrackets, text, type Poly } from "./polynomials.ts";
/** The greatest common divisors of f with h − c, for all constants c, without those that are 1. */
export const gcdOf = (f: Poly, h: Poly, p: number) =>
  Array.from({ length: p }, (_, c) => common(f, h.map((x, i) => (i ? x : x - c)), p)).filter((g) => degree(g) > 0);
