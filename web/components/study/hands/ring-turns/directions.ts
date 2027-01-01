// Directions of Gaussian integers: powers of 1 + i, and one exponent for each prime number with the remainder 1 modulo 4.

export type G = [number, number];
export const mul = ([a, b]: G, [c, d]: G): G => [a * c - b * d, a * d + b * c];
const over = ([a, b]: G, [c, d]: G): G | null => {
  const n = c * c + d * d;
  const [x, y] = [a * c + b * d, b * c - a * d];
  return x % n || y % n ? null : [x / n, y / n];
};
/** The factor x + yi of p with x > y > 0. */
export const factorOf = (p: number): G => {
  for (let y = 1; ; y++) {
    const x = Math.round(Math.sqrt(p - y * y));
    if (x * x + y * y === p) return [x, y];
  }
};
export type Direction = { e: number; n: Map<number, number> };
/** The exponents of the direction of z ≠ 0. */
export function direction(z: G): Direction {
  const n = new Map<number, number>();
  for (let p = 5; p <= z[0] ** 2 + z[1] ** 2; p += 4) {
    if (Array.from({ length: Math.floor(Math.sqrt(p)) - 1 }, (_, i) => i + 2).some((d) => p % d === 0)) continue;
    const [x, y] = factorOf(p);
    for (const [f, s] of [[[x, y], 1], [[x, -y], -1]] as [G, number][])
      for (let q = over(z, f); q; q = over(z, f)) {
        z = q;
        n.set(p, (n.get(p) ?? 0) + s);
      }
    if (!n.get(p)) n.delete(p);
  }
  // Only units, powers of 1 + i and positive numbers are left.
  const [a, b] = z.map(Math.sign);
  return { e: ["1 0", "1 1", "0 1", "-1 1", "-1 0", "-1 -1", "0 -1", "1 -1"].indexOf(`${a + 0} ${b + 0}`), n };
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** After how many turns one looks in the first direction again, or null. */
export const closes = (d: Direction) => (d.n.size ? null : 8 / gcd(8, d.e));
/** The smallest m > 0, or m = 0 and n > 0, such that m turns by the one and n by the other lead back. A negative number goes the other way round. */
export function relation(a: Direction, b: Direction): [number, number] | null {
  if (closes(a)) return [closes(a)!, 0];
  if (closes(b)) return [0, closes(b)!];
  const primes = [...new Set([...a.n.keys(), ...b.n.keys()])];
  const [v, w] = [a, b].map((d) => primes.map((p) => d.n.get(p) ?? 0));
  const i = v.findIndex(Boolean);
  if (v.some((x, k) => x * w[i] !== w[k] * v[i])) return null;
  const g = gcd(v[i], w[i]) * Math.sign(w[i]);
  const [m, n] = [w[i] / g, -v[i] / g];
  const k = 8 / gcd(8, m * a.e + n * b.e);
  return [m * k, n * k];
}
/** The angle in degrees, from 0 to 360. */
export const angle = ([a, b]: G) => ((Math.atan2(b, a) * 180) / Math.PI + 360) % 360;
export const same = (a: Direction, b: Direction) => a.e === b.e && a.n.size === b.n.size && [...a.n].every(([p, k]) => b.n.get(p) === k);
