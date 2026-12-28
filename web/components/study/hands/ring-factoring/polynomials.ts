// Polynomials as lists of coefficients, the constant term first: over the integers, and modulo a prime.

import { gcd } from "../ring-cancel/residues.ts";

export type Poly = number[];
export const trim = (f: Poly) => {
  let n = f.length;
  while (n && !f[n - 1]) n--;
  return f.slice(0, n);
};
/** −1 for the polynomial 0. */
export const degree = (f: Poly) => trim(f).length - 1;
export const at = (f: Poly, x: number) => f.reduceRight((v, c) => v * x + c, 0);
export const times = (f: Poly, g: Poly): Poly => {
  const out = Array<number>(Math.max(0, f.length + g.length - 1)).fill(0);
  f.forEach((a, i) => g.forEach((b, j) => (out[i + j] += a * b)));
  return out;
};
/** f(X + t). */
export const shift = (f: Poly, t: number) => f.reduceRight<Poly>((v, c) => times(v, [t, 1]).map((x, i) => (i ? x : x + c)), [0]).slice(0, f.length);
const small = (n: number) => [...String(n)].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(c)]).join("");
/** In plain text, the highest power first. */
export function text(f: Poly, letter = "X") {
  const parts = trim(f).flatMap((c, i) => (c ? [{ c, i }] : []));
  if (!parts.length) return "0";
  return parts
    .reverse()
    .map(({ c, i }, k) => {
      const sign = k ? (c < 0 ? " − " : " + ") : c < 0 ? "−" : "";
      const power = i > 1 ? `${letter}${small(i)}` : i ? letter : "";
      return `${sign}${Math.abs(c) === 1 && i ? "" : Math.abs(c)}${power}`;
    })
    .join("");
}
export const inBrackets = (f: Poly, letter?: string) => (trim(f).filter(Boolean).length > 1 ? `(${text(f, letter)})` : text(f, letter));

// Over the integers.

/** f divided by g ≠ 0, if the quotient has integer coefficients. */
export function divide(f: Poly, g: Poly): Poly | null {
  const rest = [...f];
  const [n, d] = [degree(f), degree(g)];
  if (n < d) return n < 0 ? [] : null;
  const q = Array<number>(n - d + 1).fill(0);
  for (let k = n - d; k >= 0; k--) {
    const c = rest[k + d] / g[d];
    if (!Number.isInteger(c)) return null;
    q[k] = c;
    for (let i = 0; i <= d; i++) rest[k + i] -= c * g[i];
  }
  return rest.some(Boolean) ? null : q;
}
const divisors = (n: number) => {
  const out: number[] = [];
  for (let d = 1; d * d <= n; d++) if (n % d === 0) out.push(d, ...(d * d < n ? [n / d] : []));
  return out;
};
/**
 * A factor of positive degree at most half of that of f, with integer coefficients, or null if there is none.
 * The values of a factor divide those of f, so there are finitely many candidates. For degrees up to 5.
 */
export function factor(f: Poly): Poly | null {
  const n = degree(f);
  const places = [0, 1, -1, 2, -2, 3, -3, 4, -4];
  const zero = places.find((x) => !at(f, x));
  if (n > 1 && zero !== undefined) return [-zero + 0, 1];
  const some = places.map((x) => ({ x, d: divisors(Math.abs(at(f, x))) })).sort((a, b) => a.d.length - b.d.length);
  for (let d = 1; d <= n / 2; d++) {
    const use = some.slice(0, d + 1);
    // The polynomial of degree at most d that is 1 at one of the places and 0 at the others.
    const base = use.map(({ x }, i) => use.reduce<Poly>((p, o, j) => (j === i ? p : times(p, [-o.x / (x - o.x), 1 / (x - o.x)])), [1]));
    const go = (i: number, g: Poly): Poly | null => {
      if (i > d) {
        const whole = g.map(Math.round);
        return g.every((c, k) => Math.abs(c - whole[k]) < 1e-6) && degree(whole) === d && divide(f, whole) ? (whole[d] < 0 ? whole.map((c) => -c + 0) : whole) : null;
      }
      for (const v of use[i].d)
        for (const s of i ? [v, -v] : [v]) {
          const found = go(i + 1, g.map((c, k) => c + s * base[i][k]));
          if (found) return found;
        }
      return null;
    };
    const found = go(0, Array<number>(d + 1).fill(0));
    if (found) return found;
  }
  return null;
}
/** The greatest common divisor of the coefficients. */
export const content = (f: Poly) => f.reduce((d, c) => gcd(d, c), 0);

// Modulo a prime.

const mod = (a: number, p: number) => ((a % p) + p) % p;
export const reduce = (f: Poly, p: number) => trim(f.map((c) => mod(c, p)));
const inverse = (a: number, p: number) => Array.from({ length: p }, (_, b) => b).find((b) => (a * b) % p === 1)!;
export const monic = (f: Poly, p: number) => (f.length ? f.map((c) => (c * inverse(f.at(-1)!, p)) % p) : f);
export function remainder(f: Poly, g: Poly, p: number): { q: Poly; r: Poly } {
  const r = [...reduce(f, p)];
  const top = inverse(g.at(-1)!, p);
  const q = Array<number>(Math.max(0, r.length - g.length + 1)).fill(0);
  for (let k = q.length - 1; k >= 0; k--) {
    q[k] = (r[k + g.length - 1] * top) % p;
    g.forEach((c, i) => (r[k + i] = mod(r[k + i] - q[k] * c, p)));
  }
  return { q: trim(q), r: trim(r) };
}
export function common(f: Poly, g: Poly, p: number): Poly {
  let [a, b] = [reduce(f, p), reduce(g, p)];
  while (b.length) [a, b] = [b, remainder(a, b, p).r];
  return monic(a, p);
}
export const derivative = (f: Poly) => f.slice(1).map((c, i) => c * (i + 1));
/** The irreducible factors with leading coefficient 1, smallest degree first, each as often as it occurs. */
export function factorsModulo(f: Poly, p: number): Poly[] {
  let rest = monic(reduce(f, p), p);
  const out: Poly[] = [];
  for (let d = 1; 2 * d < rest.length; d++)
    for (let k = 0; k < p ** d && 2 * d < rest.length; k++) {
      const g = [...Array.from({ length: d }, (_, i) => Math.floor(k / p ** i) % p), 1];
      for (;;) {
        const { q, r } = remainder(rest, g, p);
        if (r.length || rest.length <= d) break;
        out.push(g);
        rest = q;
      }
    }
  return rest.length > 1 ? [...out, rest] : out;
}
/** All sums of some of the numbers. */
export const sums = (l: number[]) => [...l.reduce((s, x) => new Set([...s, ...[...s].map((y) => y + x)]), new Set([0]))].sort((a, b) => a - b);

/** A basis of the solutions of aᵖ = a modulo f, the constant 1 first. */
export function fixed(f: Poly, p: number): Poly[] {
  const n = degree(f);
  const image = Array.from({ length: n }, (_, i) => remainder([...Array<number>(p * i).fill(0), 1], f, p).r);
  // One equation for each power of x.
  const rows = Array.from({ length: n }, (_, k) => Array.from({ length: n }, (_, i) => mod((image[i][k] ?? 0) - Number(i === k), p)));
  const pivots: number[] = [];
  for (let c = 0; c < n; c++) {
    const r = pivots.length;
    const at = rows.findIndex((row, i) => i >= r && row[c]);
    if (at < 0) continue;
    [rows[r], rows[at]] = [rows[at], rows[r]];
    const top = inverse(rows[r][c], p);
    rows[r] = rows[r].map((x) => (x * top) % p);
    rows.forEach((row, i) => i !== r && row[c] && (rows[i] = row.map((x, k) => mod(x - row[c] * rows[r][k], p))));
    pivots.push(c);
  }
  return Array.from({ length: n }, (_, c) => c)
    .filter((c) => !pivots.includes(c))
    .map((c) => trim(Array.from({ length: n }, (_, k) => (k === c ? 1 : pivots.includes(k) ? mod(-rows[pivots.indexOf(k)][c], p) : 0))));
}
/** The cycles of i ↦ pi modulo n. */
export function cycles(n: number, p: number) {
  const seen = new Set<number>();
  return Array.from({ length: n }, (_, i) => i).flatMap((i) => {
    if (seen.has(i)) return [];
    const c: number[] = [];
    for (let j = i; !seen.has(j); j = (j * p) % n) {
      seen.add(j);
      c.push(j);
    }
    return [c];
  });
}

// Heights.

export const height = (a: number, p: number) => {
  if (!a) return null;
  let h = 0;
  while (a % p === 0) [h, a] = [h + 1, a / p];
  return h;
};
/** What the line from the first to the last height says: the places of points below it, and the degrees that a factor may have. */
export function edge(h: (number | null)[]) {
  const n = h.length - 1;
  const [first, last] = [h[0]!, h[n]!];
  const line = (i: number) => first + ((last - first) * i) / n;
  const below = h.flatMap((x, i) => (x !== null && x < line(i) - 1e-9 ? [i] : []));
  const whole = h.flatMap((_, i) => (((last - first) * i) % n === 0 ? [i] : []));
  return { below, whole };
}
export const isPrime = (n: number) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
/** All complex zeros, by the method of Durand and Kerner. */
export function zeros(f: Poly): [number, number][] {
  const n = degree(f);
  const a = trim(f).map((c) => c / f[n]);
  let z = Array.from({ length: n }, (_, i): [number, number] => [1.3 * Math.cos(0.4 + (2 * Math.PI * i) / n), 1.3 * Math.sin(0.4 + (2 * Math.PI * i) / n)]);
  const mul = ([a, b]: [number, number], [c, d]: [number, number]): [number, number] => [a * c - b * d, a * d + b * c];
  for (let k = 0; k < 400; k++)
    z = z.map((x, i) => {
      const v = a.reduceRight<[number, number]>((s, c) => [mul(s, x)[0] + c, mul(s, x)[1]], [0, 0]);
      const w = z.reduce<[number, number]>((s, y, j) => (j === i ? s : mul(s, [x[0] - y[0], x[1] - y[1]])), [1, 0]);
      const l = w[0] ** 2 + w[1] ** 2 || 1e-30;
      const q = mul(v, [w[0] / l, -w[1] / l]);
      return [x[0] - q[0], x[1] - q[1]];
    });
  return z;
}
/** b with bᵏ = a among the integers. */
export function root(a: number, k: number) {
  if (a < 0 && k % 2 === 0) return null;
  const b = Math.sign(a) * Math.round(Math.abs(a) ** (1 / k));
  return b ** k === a ? b + 0 : null;
}
/** Why Xⁿ − a factors over the rational numbers, for an integer a: a prime q that divides n and b with bᵠ = a, or b with −4b⁴ = a. */
export function reason(n: number, a: number): { q: number; b: number } | { four: number } | null {
  for (let q = 2; q <= n; q++) if (n % q === 0 && isPrime(q) && root(a, q) !== null) return { q, b: root(a, q)! };
  const b = a < 0 && a % 4 === 0 && n % 4 === 0 ? root(-a / 4, 4) : null;
  return b ? { four: b } : null;
}
