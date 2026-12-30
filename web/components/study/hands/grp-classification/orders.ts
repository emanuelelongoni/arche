// What the order of a group says: prime factors, Sylow's numbers, tests for simple groups, and the groups of order p²q.
import { gcd, upTo } from "../grp-permutations/perm.ts";

export const modulo = (a: number, n: number) => ((a % n) + n) % n;
export const powerOf = (t: number, k: number, n: number) => upTo(k).reduce((x) => (x * t) % n, 1 % n);
/** The order of t among the units modulo n. */
export function orderOf(t: number, n: number): number {
  let [k, x] = [1, t % n];
  while (x !== 1 % n) [k, x] = [k + 1, (x * t) % n];
  return k;
}
/** The prime factors with their exponents. */
export function factors(n: number): [number, number][] {
  const out: [number, number][] = [];
  for (let p = 2; n > 1; p++) {
    let a = 0;
    while (n % p === 0) [n, a] = [n / p, a + 1];
    if (a) out.push([p, a]);
  }
  return out;
}
export const divisors = (n: number) => upTo(n + 1).filter((d) => d && n % d === 0);

export const PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31];
/** The first p goes to the second q: p divides q − 1. */
export const LINES = PRIMES.flatMap((p) => PRIMES.filter((q) => (q - 1) % p === 0).map((q) => [p, q] as [number, number]));
export interface Built { n: bigint; phi: bigint; squares: number[]; lines: [number, number][]; free: number[] }
/** The number with these exponents at the PRIMES, and what is in the way of there being only one group. */
export function built(e: number[]): Built {
  const inside = PRIMES.filter((_, i) => e[i]);
  const lines = LINES.filter(([p, q]) => inside.includes(p) && inside.includes(q));
  return {
    n: PRIMES.reduce((t, p, i) => t * BigInt(p) ** BigInt(e[i]), 1n),
    phi: PRIMES.reduce((t, p, i) => (e[i] ? t * BigInt(p) ** BigInt(e[i] - 1) * BigInt(p - 1) : t), 1n),
    squares: PRIMES.filter((_, i) => e[i] > 1),
    lines,
    free: PRIMES.filter((r) => !inside.includes(r) && !LINES.some(([p, q]) => (p === r && inside.includes(q)) || (q === r && inside.includes(p)))),
  };
}
export const common = (a: bigint, b: bigint): bigint => (b ? common(b, a % b) : a);
/** The smallest number of order p modulo the prime q. */
export const rooted = (p: number, q: number) => upTo(q).find((u) => u > 1 && orderOf(u, q) === p)!;

/** The smallest number whose powers are all residues but 0. */
export const generator = (l: number) => upTo(l).find((g) => g && orderOf(g, l) === l - 1)!;
export const around = (l: number) => {
  const g = generator(l);
  return upTo(l - 1).map((k) => powerOf(g, k, l));
};

/** Four examples of what the generator of C₂ can do to the pairs modulo m, each an automorphism whose square is the identity: nothing, invert the second place, exchange the places, invert both. */
export const DOES: ((v: [number, number], m: number) => [number, number])[] = [(v) => v, ([a, b], m) => [a, modulo(-b, m)], ([a, b]) => [b, a], ([a, b], m) => [modulo(-a, m), modulo(-b, m)]];
export const twos = (m: number) => upTo(m).flatMap((a) => upTo(m).map((b) => [a, b] as [number, number]));
export function split(m: number, does: number) {
  const f = (v: [number, number]) => DOES[does](v, m);
  const is = (a: [number, number], b: [number, number]) => a[0] === b[0] && a[1] === b[1];
  const plus = twos(m).filter((v) => is(f(v), v));
  const minus = twos(m).filter((v) => is(f(v), DOES[3](v, m)));
  /** v as a sum of a fixed and an inverted one, if there is such a sum. */
  const sum = (v: [number, number]) => {
    for (const x of plus) {
      const y: [number, number] = [modulo(v[0] - x[0], m), modulo(v[1] - x[1], m)];
      if (minus.some((z) => is(z, y))) return [x, y];
    }
    return null;
  };
  return { f, plus, minus, both: plus.filter((v) => minus.some((z) => is(z, v))), sum };
}

export interface Row { homs: number; groups: number }
/** The four rows of the two runs, for different primes p and q: homomorphisms H → Aut(N), and how many are left up to renaming. */
export function runs(p: number, q: number): Row[] {
  const roots = (n: number, k: number) => upTo(n).filter((t) => gcd(t, n) === 1 && powerOf(t, k, n) === 1);
  /** Classes of the possible images of a generator of a cyclic group with k elements, if this generator may be changed. */
  const cyclic = (n: number, k: number) => {
    const all = roots(n, k);
    const names = new Set(all.map((t) => Math.min(...upTo(k).filter((j) => gcd(j, k) === 1).map((j) => powerOf(t, j, n)))));
    return { homs: all.length, groups: names.size };
  };
  // Matrices M modulo p with M^q = 1. As q is not p, they are conjugate exactly if trace and determinant agree.
  type M = [number, number, number, number];
  const mul = ([a, b, c, d]: M, [x, y, z, w]: M): M => [(a * x + b * z) % p, (a * y + b * w) % p, (c * x + d * z) % p, (c * y + d * w) % p];
  const one: M = [1, 0, 0, 1];
  let homs = 0;
  const names = new Set<string>();
  for (const [a, b] of twos(p)) for (const [c, d] of twos(p)) {
    const m: M = [a, b, c, d];
    const powers: M[] = [one];
    for (let k = 1; k <= q; k++) powers.push(mul(powers[k - 1], m));
    if (powers[q].join() !== one.join()) continue;
    homs++;
    names.add(powers.slice(1, q).map(([x, y, z, w]) => `${(x + w) % p} ${modulo(x * w - y * z, p)}`).sort()[0]);
  }
  const k = roots(q, p).length;
  return [cyclic(p * p, q), { homs, groups: names.size }, cyclic(q, p * p), { homs: k * k, groups: k > 1 ? 2 : 1 }];
}

/** The numbers greater than 1 of Sylow p-subgroups that Sylow's theorem allows. */
export const allowed = (n: number, p: number, a: number) => divisors(n / p ** a).filter((k) => k > 1 && k % p === 1);
/** Whether n divides k!/2. */
export const inside = (n: number, k: number) => upTo(k).reduce((x, i) => (x * (i + 1)) % (2 * n), 1) === 0;
export type Verdict = { test: 0 } | { test: 1 | 2 | 3 | 4; p: number; ks: number[] };
/** The first of the four tests that n > 1 does not pass, with the prime that shows it; 0 if it passes all. */
export function tested(n: number): Verdict {
  const f = factors(n);
  if (f.length === 1) return { test: 1, p: f[0][0], ks: [] };
  if (n % 4 === 2) return { test: 2, p: 2, ks: [] };
  const rows = f.map(([p, a]) => ({ p, ks: allowed(n, p, a) }));
  const none = rows.findLast((r) => !r.ks.length);
  if (none) return { test: 3, ...none };
  const few = rows.findLast((r) => !r.ks.some((k) => inside(n, k)));
  return few ? { test: 4, ...few } : { test: 0 };
}
export const passing = (to: number) => upTo(to + 1).filter((n) => n > 1 && !tested(n).test);
/** So many elements other than e a simple group with k > 1 Sylow subgroups of order pᵃ has at least in them. */
export const need = (p: number, a: number, k: number) => (a === 1 ? k * (p - 1) : 2 * p ** a - p ** (a - 1) - 1);
/** The index of a group of order n in the alternating group of k things. */
export const index = (n: number, k: number) => upTo(k).reduce((x, i) => x * (i + 1), 1) / 2 / n;
