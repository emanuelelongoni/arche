// Common divisors of polynomials with integer coefficients, over the rational numbers. The constant term comes first.

import { common, content, degree, derivative, factorsModulo, reduce, remainder, times, trim, type Poly } from "../ring-factoring/polynomials.ts";

/** f times the rational number that makes it primitive, with a positive leading coefficient. */
export function primitive(f: Poly): Poly {
  const g = trim(f);
  if (!g.length) return g;
  const c = content(g) * Math.sign(g.at(-1)!);
  return g.map((x) => x / c + 0);
}
/** The remainder of f on division by g ≠ 0, up to a rational factor. */
export function rest(f: Poly, g: Poly): Poly {
  let r = primitive(f);
  while (degree(r) >= degree(g)) {
    const k = degree(r) - degree(g);
    const [a, b] = [g.at(-1)!, r.at(-1)!];
    r = primitive(r.map((c, i) => c * a - (i >= k ? b * g[i - k] : 0)).slice(0, -1));
  }
  return r;
}
/** All remainders of repeated division up to rational factors, the polynomial 0 left out. The last one is the greatest common divisor. */
export function chain(f: Poly, g: Poly): Poly[] {
  const all = [primitive(f), primitive(g)];
  while (all.at(-1)!.length) all.push(rest(all.at(-2)!, all.at(-1)!));
  return all.slice(0, -1);
}
/** The resultant: the determinant of the matrix of (u, v) ↦ uf + vg, for deg u < deg g and deg v < deg f. Whole steps only. */
export function resultant(f: Poly, g: Poly) {
  const [m, n] = [degree(f), degree(g)];
  const row = (h: Poly, k: number) => [...Array<number>(k).fill(0), ...trim(h).reverse(), ...Array<number>(m + n - k - degree(h) - 1).fill(0)];
  const a = [...Array.from({ length: n }, (_, k) => row(f, k)), ...Array.from({ length: m }, (_, k) => row(g, k))];
  let [sign, last] = [1, 1];
  for (let k = 0; k < m + n - 1; k++) {
    const at = a.findIndex((r, i) => i >= k && r[k]);
    if (at < 0) return 0;
    if (at !== k) [a[k], a[at], sign] = [a[at], a[k], -sign];
    for (let i = k + 1; i < m + n; i++) for (let j = k + 1; j < m + n; j++) a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) / last;
    last = a[k][k];
  }
  return sign * a[m + n - 1][m + n - 1] + 0;
}

/** The three factors that the reader takes several times. */
export const FACTORS: Poly[] = [[0, 1], [1, 1], [-1, -1, 1]];
export const build = (e: number[]) => e.flatMap((k, i) => Array<Poly>(k).fill(FACTORS[i])).reduce<Poly>((a, b) => times(a, b), [1]);
/** How often each factor occurs in the greatest common divisor D of f and f′, for f = build(e). Found by division, in characteristic p or 0. */
export function lost(e: number[], p: number) {
  const f = build(e);
  const d = p ? common(f, derivative(f), p) : chain(f, derivative(f)).at(-1)!;
  return { f, d, times: FACTORS.map((g) => multiplicity(d, g, p)) };
}
function multiplicity(f: Poly, g: Poly, p: number) {
  let k = 0;
  for (let h = f; degree(h) >= degree(g); k++) {
    if (p) {
      const { q, r } = remainder(h, reduce(g, p), p);
      if (r.length) break;
      h = q;
    } else {
      if (rest(h, g).length) break;
      // Exact division by a polynomial with leading coefficient 1.
      const r = [...h];
      const q = Array<number>(degree(h) - degree(g) + 1).fill(0);
      for (let i = q.length - 1; i >= 0; i--) {
        q[i] = r[i + degree(g)];
        g.forEach((c, j) => (r[i + j] -= q[i] * c));
      }
      h = q;
    }
  }
  return k;
}
/** The prime numbers that divide n ≠ 0. */
export function primesIn(n: number) {
  const out: number[] = [];
  n = Math.abs(n);
  for (let p = 2; p * p <= n; p++) if (n % p === 0) for (out.push(p); n % p === 0; ) n /= p;
  return n > 1 ? [...out, n] : out;
}
/** What f and g have in common modulo p, and a common zero among the remainders if there is one. */
export function meet(f: Poly, g: Poly, p: number) {
  const d = common(f, g, p);
  const line = factorsModulo(d, p).find((h) => h.length === 2);
  return { d, zero: line ? (p - line[0]) % p : null };
}
export const discriminant = (p: number, q: number) => -4 * p ** 3 - 27 * q ** 2 + 0;
