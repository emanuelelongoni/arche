// The walk x -> (x + 2/x)/2 from a whole number, in fractions, and what it means modulo powers of a prime.

export type Side = [bigint, bigint];
const gcd = (a: bigint, b: bigint): bigint => (b ? gcd(b, a % b) : a < 0n ? -a : a);
const low = ([a, b]: Side): Side => [a / gcd(a, b), b / gcd(a, b)];
export const step = ([a, b]: Side): Side => low([a * a + 2n * b * b, 2n * a * b]);
export const sides = (s: number, n = 3) => {
  const out: Side[] = [[BigInt(s), 1n]];
  for (let k = 0; k < n; k++) out.push(step(out[k]));
  return out;
};
/** The numerator of the area minus 2. */
export const excess = ([a, b]: Side) => a * a - 2n * b * b;
/** What is squared again and again: s² - 2, without the factor 2 that is cancelled. */
export const core = (s: number) => (s % 2 ? s * s - 2 : (s * s - 2) / 2);
export function factors(n: number): [number, number][] {
  const out: [number, number][] = [];
  let m = Math.abs(n);
  for (let p = 2; m > 1; p++) {
    let e = 0;
    while (m % p === 0) [m, e] = [m / p, e + 1];
    if (e) out.push([p, e]);
  }
  return out;
}
const mod = (a: bigint, m: bigint) => ((a % m) + m) % m;
export function inverse(a: bigint, m: bigint): bigint {
  let [r, s, u, v] = [mod(a, m), m, 1n, 0n];
  while (s) [r, s, u, v] = [s, r % s, v, u - (r / s) * v];
  return mod(u, m);
}
/** The remainder of a fraction modulo m. */
export const remainder = ([a, b]: Side, m: bigint) => mod(a * inverse(b, m), m);
