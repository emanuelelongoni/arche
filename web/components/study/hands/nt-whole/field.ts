import { gcd, mod, upTo } from "../nt-division/whole.ts";

/** A fraction in lowest terms, with a positive denominator. */
export type Q = { n: bigint; d: bigint };
const big = (a: bigint, b: bigint): bigint => (b ? big(b, a % b) : a < 0n ? -a : a);
export const q = (n: number | bigint, d: number | bigint = 1): Q => {
  const [x, y] = [BigInt(n), BigInt(d)];
  const g = big(x, y) * (y < 0n ? -1n : 1n);
  return { n: x / g, d: y / g };
};
export const add = (a: Q, b: Q) => q(a.n * b.d + b.n * a.d, a.d * b.d);
export const mul = (a: Q, b: Q) => q(a.n * b.n, a.d * b.d);
export const num = (a: Q) => Number(a.n) / Number(a.d);

/** Trace and norm of (a + b√d) / c. */
export const traceNorm = (a: number, b: number, c: number, d: number) => ({ trace: q(2 * a, c), norm: q(a * a - d * b * b, c * c) });
export const isWhole = (a: number, b: number, c: number, d: number) => {
  const { trace, norm } = traceNorm(a, b, c, d);
  return trace.d === 1n && norm.d === 1n;
};
/** The powers α^0, …, α^n of α = (a + b√d) / c, b ≠ 0: the coordinates x + yα, the least common denominator of both, and α^k + ᾱ^k. */
export function powers(a: number, b: number, c: number, d: number, n: number) {
  const { trace, norm } = traceNorm(a, b, c, d);
  const minus = mul(norm, q(-1));
  let [x, y] = [q(1), q(0)];
  return upTo(n + 1).map((k) => {
    const row = { k, x, y, den: (x.d * y.d) / big(x.d, y.d), sum: add(mul(x, q(2)), mul(y, trace)) };
    [x, y] = [mul(minus, y), add(x, mul(trace, y))];
    return row;
  });
}
/** The least positive integer that makes (a + b√d) / c whole. */
export const clear = (a: number, b: number, c: number, d: number) => upTo(c).map((k) => k + 1).find((k) => isWhole(k * a, k * b, c, d))!;

/** Multiplication by a + b√d on the numbers x + y√d with integers x, y: the norm, whether (x, y) is reached, and the least denominator of the inverse. */
export function moves(a: number, b: number, d: number) {
  const N = a * a - d * b * b;
  const reached = (x: number, y: number) => (N ? mod(x * a - d * b * y, N < 0 ? -N : N) === 0 && mod(y * a - x * b, N < 0 ? -N : N) === 0 : !x && !y);
  const g = gcd(gcd(a, b), N);
  return { N, reached, inverse: N ? { a: (Math.sign(N) * a) / g, b: (-Math.sign(N) * b) / g, m: Math.abs(N) / g } : null };
}

/** The number a + bθ + cθ² with θ³ = 2: its norm, its inverse (x + yθ + zθ²) / m in lowest terms, and its three images. */
export function cube(a: number, b: number, c: number) {
  const N = a ** 3 + 2 * b ** 3 + 4 * c ** 3 - 6 * a * b * c;
  const adj = [a * a - 2 * b * c, 2 * c * c - a * b, b * b - a * c];
  const g = adj.reduce((g, x) => gcd(g, x), N) * (N < 0 ? -1 : 1);
  const t = Math.cbrt(2);
  const h = Math.sqrt(3) / 2;
  const [p, r] = [b * t, c * t * t];
  return {
    N,
    inverse: N ? { of: adj.map((x) => x / g), m: N / g } : null,
    images: [
      [a + p + r, 0],
      [a - (p + r) / 2, h * (p - r)],
      [a - (p + r) / 2, h * (r - p)],
    ],
  };
}

/** The discriminant of X³ + pX + q, its rational roots, its three complex roots, and the primes whose square divides it. */
export function cubic(p: number, s: number) {
  const disc = -4 * p ** 3 - 27 * s * s;
  const value = (x: number) => x ** 3 + p * x + s;
  const rational = upTo(2 * Math.abs(s) + 3 + 2 * Math.abs(p)).map((k) => k - Math.abs(s) - Math.abs(p) - 1).filter((x) => value(x) === 0);
  const f: { p: number; e: number }[] = [];
  let m = Math.abs(disc);
  for (let l = 2; l * l <= m; l++) for (; m % l === 0; m /= l) f.at(-1)?.p === l ? f.at(-1)!.e++ : f.push({ p: l, e: 1 });
  if (m > 1) f.at(-1)?.p === m ? f.at(-1)!.e++ : f.push({ p: m, e: 1 });
  return { disc, rational, factors: f, roots: roots(p, s) };
}
function roots(p: number, s: number): [number, number][] {
  // one real root by bisection, and the quadratic equation that is left
  let [lo, hi] = [-60, 60];
  for (let i = 0; i < 80; i++) {
    const m = (lo + hi) / 2;
    if (m ** 3 + p * m + s > 0) hi = m;
    else lo = m;
  }
  const r = (lo + hi) / 2;
  const D = -3 * r * r - 4 * p;
  if (Math.abs(D) < 1e-7) return [[r, 0], [-r / 2, 0], [-r / 2, 0]];
  const w = Math.sqrt(Math.abs(D)) / 2;
  return D > 0 ? [[r, 0], [-r / 2 + w, 0], [-r / 2 - w, 0]] : [[r, 0], [-r / 2, w], [-r / 2, -w]];
}
/** Is (a + bθ + cθ²) / l whole, for a root θ of X³ + pX + s? By the characteristic polynomial. */
export function thirdWhole(a: number, b: number, c: number, l: number, p: number, s: number) {
  // the columns are the products with 1, θ, θ²; θ³ = -pθ - s
  const M = [
    [a, -s * c, -s * b],
    [b, a - p * c, -s * c - p * b],
    [c, b, a - p * c],
  ];
  const tr = M[0][0] + M[1][1] + M[2][2];
  const minor = (i: number, j: number) => M[i][i] * M[j][j] - M[i][j] * M[j][i];
  const two = minor(0, 1) + minor(0, 2) + minor(1, 2);
  const det = M[0][0] * minor(1, 2) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
  return mod(tr, l) === 0 && mod(two, l * l) === 0 && mod(det, l ** 3) === 0;
}
/** The first whole number (a + bθ + cθ²) / l with coefficients from 0 to l - 1, not all 0. It is enough to try those whose last coefficient that is not 0 is 1. */
export function missing(l: number, p: number, s: number): [number, number, number] | null {
  for (const [c, b0] of [[0, 1], [1, l]]) for (let b = c ? 0 : 1; b < (c ? b0 : 2); b++) for (let a = 0; a < l; a++) if (thirdWhole(a, b, c, l, p, s)) return [a, b, c];
  return null;
}
