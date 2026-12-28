// Lagrange's formula with exact fractions, and the parts of a vector under the shift (a, b, c) -> (c, a, b).
import { gcd, inverse, mod } from "../ring-quotient/integers.ts";

export type Frac = [number, number];
export const frac = (n: number, d = 1): Frac => {
  const g = gcd(n, d) * Math.sign(d) || 1;
  return [n / g || 0, d / g];
};
export const add = ([a, b]: Frac, [c, d]: Frac) => frac(a * d + c * b, b * d);
export const mul = ([a, b]: Frac, [c, d]: Frac) => frac(a * c, b * d);

export type Spot = { x: number; y: number };
/** The coefficients of L_i, which is 1 at the i-th place and 0 at the others, the constant one first. */
export function basis(xs: number[], i: number): Frac[] {
  return xs.reduce<Frac[]>(
    (p, a, j) => {
      if (j === i) return p;
      const c = frac(1, xs[i] - a);
      const out: Frac[] = Array.from({ length: p.length + 1 }, () => frac(0));
      p.forEach((k, e) => {
        out[e + 1] = add(out[e + 1], mul(k, c));
        out[e] = add(out[e], mul(mul(k, c), frac(-a)));
      });
      return out;
    },
    [frac(1)],
  );
}
/** The polynomial of degree less than the number of places with the given values. The places must be different. */
export function through(s: Spot[]): Frac[] {
  const xs = s.map((p) => p.x);
  const out: Frac[] = s.map(() => frac(0));
  s.forEach((p, i) => basis(xs, i).forEach((k, e) => (out[e] = add(out[e], mul(k, frac(p.y))))));
  return out;
}
export const valueOf = (p: Frac[], x: number) => p.reduceRight((v, [n, d]) => v * x + n / d, 0);
export const degree = (p: Frac[]) => p.findLastIndex(([n]) => n !== 0);

export type Vec3 = [number, number, number];
/** The line part (the mean three times) and the rest, modulo a prime p, or null if 3 is zero there. */
export function parts(v: Vec3, p: number): { mean: number; rest: Vec3 } | null {
  const third = inverse(3, p);
  if (third === null) return null;
  const mean = mod((v[0] + v[1] + v[2]) * third, p);
  return { mean, rest: v.map((a) => mod(a - mean, p)) as Vec3 };
}
