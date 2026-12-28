import { mod, upTo } from "../nt-division/whole.ts";

export const isPrime = (n: number) => n > 1 && !upTo(Math.floor(Math.sqrt(n)) - 1).some((k) => n % (k + 2) === 0);
export const primes = (n: number) => upTo(n + 1).filter(isPrime);
export type Z = [number, number];
export const times = ([a, b]: Z, [c, d]: Z): Z => [a * c - b * d, a * d + b * c];
export const size = ([a, b]: Z) => a * a + b * b;

/** Integers x > y > 0 with x² + y² = p, for a prime that leaves the remainder 1 modulo 4. */
export function two(p: number): Z | null {
  for (let y = 1; 2 * y * y <= p; y++) {
    const x = Math.round(Math.sqrt(p - y * y));
    if (x * x + y * y === p) return [x, y];
  }
  return null;
}
/** All pairs x ≥ y ≥ 0 with x² + y² = n. */
export function ways(n: number): Z[] {
  const out: Z[] = [];
  for (let y = 0; 2 * y * y <= n; y++) {
    const x = Math.round(Math.sqrt(n - y * y));
    if (x * x + y * y === n) out.push([x, y]);
  }
  return out.reverse();
}
/** One factor of each pair: x + yi, or its mirror image. */
export const choose = (list: number[], flipped: boolean[]): Z => list.reduce<Z>((z, p, i) => times(z, two(p)!.map((v, j) => (j && flipped[i] ? -v : v)) as Z), [1, 0]);

/** A Gaussian integer other than 0 as a unit times Gaussian primes: 1 + i, primes 3 modulo 4, and x ± yi with x > y > 0. */
export function factor(z: Z) {
  const out: { z: Z; e: number }[] = [];
  let rest = z;
  const divide = (w: Z) => {
    const n = size(w);
    let e = 0;
    for (;;) {
      const t = times(rest, [w[0], -w[1]]);
      if (t[0] % n || t[1] % n) break;
      rest = [t[0] / n, t[1] / n];
      e++;
    }
    if (e) out.push({ z: w, e });
  };
  for (let p = 2; p <= size(rest); p++) {
    if (size(rest) % p || !isPrime(p)) continue;
    if (p === 2) divide([1, 1]);
    else if (p % 4 === 3) divide([p, 0]);
    else {
      const [x, y] = two(p)!;
      divide([x, y]);
      divide([x, -y]);
    }
  }
  return { unit: rest, primes: out };
}

/** For a prime p: the least a > 0 with a² = -1 modulo p, and the first two different pairs from 0 to s, s² < p, with the same u - av. */
export function smallPair(p: number) {
  const a = upTo(p).find((a) => a > 0 && (a * a + 1) % p === 0);
  const s = Math.ceil(Math.sqrt(p)) - 1;
  if (!a) return { a: null, s, pairs: null };
  const seen = new Map<number, Z>();
  for (const v of upTo(s + 1))
    for (const u of upTo(s + 1)) {
      const r = mod(u - a * v, p);
      const old = seen.get(r);
      if (old) return { a, s, pairs: [[u, v], old] as [Z, Z] };
      seen.set(r, [u, v]);
    }
  return { a, s, pairs: null };
}

/** The values r of √-5 modulo p. */
export const values = (p: number) => upTo(p).filter((r) => (r * r + 5) % p === 0);
/** Two shortest numbers a + b√-5 that span the ideal of all with a + br = 0 modulo p. */
export function ideal(p: number, r: number): [Z, Z] {
  const N = ([a, b]: Z) => a * a + 5 * b * b;
  const dot = (u: Z, v: Z) => u[0] * v[0] + 5 * u[1] * v[1];
  let [u, v]: Z[] = [[p, 0], [-r, 1]];
  for (;;) {
    if (N(v) < N(u)) [u, v] = [v, u];
    const k = Math.round(dot(u, v) / N(u));
    if (!k) return [u, v];
    v = [v[0] - k * u[0], v[1] - k * u[1]];
  }
}

/** X³ + tX + s modulo a prime p: the roots with their multiplicities, and the lengths of the blocks. */
export function modulo(p: number, t: number, s: number) {
  const roots = upTo(p).filter((x) => mod(mod(x * x + t, p) * x + s, p) === 0);
  const blocks: { f: number; e: number; r?: number }[] = [];
  if (!roots.length) blocks.push({ f: 3, e: 1 });
  let left = 3;
  for (const r of roots) {
    // r is a double root exactly if the quotient X² + rX + r² + t vanishes at r, and so on
    const e = mod(3 * r * r + t, p) ? 1 : mod(3 * r, p) ? 2 : 3;
    blocks.push({ f: 1, e, r });
    left -= e;
  }
  if (roots.length && left) blocks.push({ f: left, e: 1 });
  return blocks;
}
