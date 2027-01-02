// Exact linear algebra on small tables, over the rational numbers or over the remainders by a prime number.

/** A rational number in lowest terms, with a positive denominator. */
export type Q = readonly [number, number];
export type Field<T> = { zero: T; one: T; add: (a: T, b: T) => T; mul: (a: T, b: T) => T; neg: (a: T) => T; inv: (a: T) => T; is0: (a: T) => boolean };

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const q = (n: number, d = 1): Q => {
  const g = gcd(n, d) * Math.sign(d);
  return [n / g || 0, d / g];
};
export const QQ: Field<Q> = {
  zero: [0, 1],
  one: [1, 1],
  add: (a, b) => q(a[0] * b[1] + b[0] * a[1], a[1] * b[1]),
  mul: (a, b) => q(a[0] * b[0], a[1] * b[1]),
  neg: (a) => [-a[0] || 0, a[1]],
  inv: (a) => q(a[1], a[0]),
  is0: (a) => a[0] === 0,
};
export const mod = (n: number, p: number) => ((n % p) + p) % p;
/** The field with p elements, for a small prime number p. */
export const FF = (p: number): Field<number> => ({
  zero: 0,
  one: 1,
  add: (a, b) => mod(a + b, p),
  mul: (a, b) => mod(a * b, p),
  neg: (a) => mod(-a, p),
  inv: (a) => Array.from({ length: p }, (_, i) => i).find((b) => mod(a * b, p) === 1)!,
  is0: (a) => a === 0,
});

export const dot = <T>(F: Field<T>, a: T[], b: T[]) => a.reduce((s, x, i) => F.add(s, F.mul(x, b[i])), F.zero);
export const times = <T>(F: Field<T>, A: T[][], B: T[][]) => A.map((r) => B[0].map((_, j) => dot(F, r, B.map((s) => s[j]))));
/** The matrix whose columns are the given vectors, with `rows` rows. */
export const columns = <T>(vs: T[][], rows: number) => Array.from({ length: rows }, (_, i) => vs.map((v) => v[i]));
const unit = <T>(F: Field<T>, n: number, k: number) => Array.from({ length: n }, (_, i) => (i === k ? F.one : F.zero));

/** The reduced matrix and the columns of its pivots. `E` is what the steps have made of the identity matrix, so E·A is the reduced matrix. */
export function reduce<T>(F: Field<T>, A: T[][]) {
  const R = A.map((r) => [...r]);
  const E = A.map((_, i) => unit(F, A.length, i));
  const pivots: number[] = [];
  const both = (f: (M: T[][]) => void) => [R, E].forEach(f);
  for (let j = 0; j < (A[0]?.length ?? 0) && pivots.length < A.length; j++) {
    const row = pivots.length;
    const i = R.findIndex((r, k) => k >= row && !F.is0(r[j]));
    if (i < 0) continue;
    const by = F.inv(R[i][j]);
    both((M) => {
      [M[row], M[i]] = [M[i], M[row]];
      M[row] = M[row].map((x) => F.mul(by, x));
    });
    R.forEach((_, k) => {
      if (k === row || F.is0(R[k][j])) return;
      const c = F.neg(R[k][j]);
      both((M) => (M[k] = M[k].map((x, l) => F.add(x, F.mul(c, M[row][l])))));
    });
    pivots.push(j);
  }
  return { R, E, pivots };
}
export const rank = <T>(F: Field<T>, A: T[][]) => reduce(F, A).pivots.length;
/** A basis of the x with Ax = 0, for a matrix with n columns: one vector for each column without a pivot. */
export function kernel<T>(F: Field<T>, A: T[][], n = A[0].length) {
  const { R, pivots } = reduce(F, A);
  return Array.from({ length: n }, (_, j) => j)
    .filter((j) => !pivots.includes(j))
    .map((j) => Array.from({ length: n }, (_, i) => (i === j ? F.one : pivots.includes(i) ? F.neg(R[pivots.indexOf(i)][j]) : F.zero)));
}
/** One solution of Ax = b, or a witness that there is none: numbers for the rows with which the left sides add up to 0 and the right sides to 1. */
export function solve<T>(F: Field<T>, A: T[][], b: T[]): { x: T[]; witness?: undefined } | { x?: undefined; witness: T[] } {
  const { E, pivots } = reduce(F, A);
  const c = E.map((r) => dot(F, r, b));
  const bad = c.findIndex((v, i) => i >= pivots.length && !F.is0(v));
  if (bad >= 0) return { witness: E[bad].map((v) => F.mul(F.inv(c[bad]), v)) };
  return { x: A[0].map((_, j) => (pivots.includes(j) ? c[pivots.indexOf(j)] : F.zero)) };
}
