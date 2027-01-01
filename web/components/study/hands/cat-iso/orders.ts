// The divisors of a number, ordered by "divides", and matchings between two such orders.

export const divisors = (n: number) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
/** The primes of n with their exponents, the largest exponent first. */
export function primes(n: number): [number, number][] {
  const out: [number, number][] = [];
  for (let p = 2, m = n; m > 1; p++) {
    let e = 0;
    while (m % p === 0) [m, e] = [m / p, e + 1];
    if (e) out.push([p, e]);
  }
  return out.sort((a, b) => b[1] - a[1] || a[0] - b[0]);
}
export const exponent = (d: number, p: number) => {
  let e = 0;
  while (d % p === 0) [d, e] = [d / p, e + 1];
  return e;
};
/** How many pairs (a, b) of divisors of n there are with a dividing b, a = b included. */
export const pairs = (n: number) => divisors(n).reduce((s, b) => s + divisors(b).length, 0);
/** A pair of divisors of m that divide, while their images do not; null if the matching keeps all. */
export function broken(from: number[], to: number[]): [number, number] | null {
  for (let i = 0; i < from.length; i++) for (let j = 0; j < from.length; j++) if (from[j] % from[i] === 0 && to[j] % to[i]) return [i, j];
  return null;
}
/** The images of the divisors of m under an isomorphism to the divisors of n, made by exchanging the primes; null if there is none. */
export function isomorphism(m: number, n: number): number[] | null {
  const [ps, qs] = [primes(m), primes(n)];
  if (ps.map((p) => p[1]).join() !== qs.map((q) => q[1]).join()) return null;
  return divisors(m).map((d) => ps.reduce((r, [p], i) => r * qs[i][0] ** exponent(d, p), 1));
}
/** Where a divisor stands in the drawing: to the side by its primes, up by how many primes it has. */
export function spot(n: number, d: number): [number, number] {
  const side = [[0], [-1, 1], [-1, 1, 0.25]];
  const ps = primes(n);
  const at = ps.map(([p]) => exponent(d, p));
  return [at.reduce((s, e, i) => s + e * (side[ps.length - 1]?.[i] ?? 0), 0), at.reduce((s, e) => s + e, 0)];
}
