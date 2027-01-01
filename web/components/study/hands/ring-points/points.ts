// Values of integers, fractions, polynomials and functions at points, for the readings on points of a ring.
import { euclid, gcd, inverse, mod, upTo } from "../ring-quotient/integers.ts";
import { primesIn } from "../ring-spec/spectrum.ts";

export const PLACES = [2, 3, 5, 7, 11, 13];

/** The elements of ℤ/n with the same value as x at every prime divisor of n. */
export function alike(x: number, n: number) {
  const seen = primesIn(n);
  return upTo(n).filter((y) => seen.every((p) => (x - y) % p === 0));
}

/** The value of a polynomial with integer coefficients, the constant one first, at x + iy. */
export const complexValue = (c: number[], x: number, y: number) => c.reduceRight<[number, number]>(([u, v], k) => [u * x - v * y + k, u * y + v * x], [0, 0]);

/** ℤ/n with an inverse for s: how many hours are left, the least number of factors s that kill their multiples, and one s-th.
 * Dividing by a common factor with s loses no divisor of n that is coprime to s, so the largest one is left in the end. */
export function insist(n: number, s: number) {
  let left = n;
  for (let g = gcd(left, s); left > 1 && g > 1; g = gcd(left, s)) left /= g;
  let k = 0;
  while (mod(s ** k * left, n)) k++;
  return { left, k, one: inverse(s, left)! };
}

/** a/b in lowest terms, with its value at p, or null where the denominator is zero. b is not 0. */
export function atPrime(a: number, b: number, p: number) {
  const g = gcd(a, b);
  const [x, y] = [a / g, b / g];
  return y % p ? mod(x * inverse(y, p)!, p) : null;
}
/** The k for which x = p^k · v, with p in neither part of v. x is not 0. */
export const order = (x: number, p: number): number => (x % p ? 0 : 1 + order(x / p, p));

/** Tents with the tops c and the half width w on the interval from 0 to 20: the closed pieces where all of them are 0. */
export function bare(c: number[], w: number) {
  const out: [number, number][] = [];
  let from = 0;
  for (const x of [...c].sort((a, b) => a - b)) {
    if (x - w >= from) out.push([from, x - w]);
    from = Math.max(from, x + w);
  }
  if (from <= 20) out.push([from, 20]);
  return out;
}
export const tent = (c: number, w: number, t: number) => Math.max(0, 1 - Math.abs(t - c) / w);

/** A path through these places of a drawing. Six decimals, so that a small positive value is not drawn as a zero. */
export const through = (places: [number, number][]) => "M" + places.map(([x, y]) => `${x.toFixed(6)} ${y.toFixed(6)}`).join("L");

/** Four figures in the plane, each given by an irreducible polynomial. */
export const FIGURES: { name: string; f: (x: number, y: number) => number }[] = [
  { name: "Y", f: (_, y) => y },
  { name: "X − 1", f: (x) => x - 1 },
  { name: "Y − X²", f: (x, y) => y - x * x },
  { name: "X² + Y² − 2", f: (x, y) => x * x + y * y - 2 },
];

/** Whether a divides b near p, for positive a and b, and the least r > 0 with rb a multiple of a. */
export const dividesNear = (a: number, b: number, p: number) => order(a, p) <= order(b, p);
export const doesWork = (a: number, b: number) => a / Math.abs(euclid(a, b)[0]);
