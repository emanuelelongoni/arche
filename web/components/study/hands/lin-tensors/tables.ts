// Tables of tensors, companion matrices side by side, and polygons that are cut: all without React.
import { QQ, q, reduce, solve, times, type Q } from "../lin-shared/exact.ts";

/** A shortest sum of products of a column and a row for a table: the columns of the pivots, and the rows of the reduced table. */
export function shortest(C: number[][]): { column: number[]; row: Q[] }[] {
  const { R, pivots } = reduce(QQ, C.map((r) => r.map((n) => q(n))));
  return pivots.map((j, k) => ({ column: C.map((r) => r[j]), row: R[k] }));
}
/** The matrix of T in the basis b₁, b₂, or null if the two vectors are no basis. */
export function inBasis(T: number[][], b: [number[], number[]]): Q[][] | null {
  const B = [0, 1].map((i) => b.map((v) => q(v[i])));
  const TB = times(QQ, T.map((r) => r.map((n) => q(n))), B);
  const cols = [0, 1].map((j) => solve(QQ, B, TB.map((r) => r[j])).x);
  if (b[0][0] * b[1][1] === b[0][1] * b[1][0]) return null;
  return [0, 1].map((i) => cols.map((c) => c![i]));
}

/** The matrix that belongs to t² + bt + c. */
export const companion = (b: number, c: number) => [[0, -c], [1, -b]];
const one = [[1, 0], [0, 1]];
/** A ⊗ B as a table of blocks. */
export const side = (A: number[][], B: number[][]) => A.flatMap((r) => B.map((s) => r.flatMap((a) => s.map((b) => a * b || 0))));
const add = (A: number[][], B: number[][]) => A.map((r, i) => r.map((x, j) => x + B[i][j]));
export const sum = (A: number[][], B: number[][]) => add(side(A, one), side(one, B));
/** The characteristic polynomial of a table of whole numbers, the highest coefficient first. */
export function characteristic(M: number[][]): number[] {
  const n = M.length;
  const out = [1];
  let N = M.map((r) => r.map(() => 0));
  for (let k = 1; k <= n; k++) {
    // Each round multiplies by M and takes a trace, which is a multiple of k.
    const P = N.map((r, i) => r.map((x, j) => x + (i === j ? out[k - 1] : 0)));
    N = M.map((r) => P[0].map((_, j) => r.reduce((s, x, l) => s + x * P[l][j], 0)));
    out.push(-N.reduce((s, r, i) => s + r[i], 0) / k || 0);
  }
  return out;
}
export type C = readonly [number, number];
/** The two complex roots of t² + bt + c. */
export function roots(b: number, c: number): [C, C] {
  const D = b * b - 4 * c;
  const w = Math.sqrt(Math.abs(D)) / 2;
  return D < 0 ? [[-b / 2, w], [-b / 2, -w]] : [[-b / 2 + w, 0], [-b / 2 - w, 0]];
}

/** The greatest common divisor of m and n, and whole numbers u and v with um + vn = d. */
export function common(m: number, n: number): { d: number; u: number; v: number } {
  if (!n) return { d: m, u: 1, v: 0 };
  const { d, u, v } = common(n, m % n);
  return { d, u: v, v: u - Math.floor(m / n) * v || 0 };
}

export type P = [number, number];
const cross = (a: P, b: P, c: P) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
/** The inner angles of a convex polygon, in degrees. */
export const angles = (p: P[]) =>
  p.map((x, i) => {
    const [a, b] = [p[(i + p.length - 1) % p.length], p[(i + 1) % p.length]].map((y) => [y[0] - x[0], y[1] - x[1]]);
    return (Math.atan2(Math.abs(a[0] * b[1] - a[1] * b[0]), a[0] * b[0] + a[1] * b[1]) * 180) / Math.PI;
  });
/** A convex polygon cut along the line through l and m. Every corner remembers whether it was a corner before, or lies on a side. */
export function cut(p: P[], l: P, m: P): { at: P; old: number | null }[][] {
  const s = p.map((x) => cross(l, m, x));
  if (s.every((x) => x >= 0) || s.every((x) => x <= 0)) return [p.map((at, old) => ({ at, old }))];
  return [1, -1].map((sign) =>
    p.flatMap((at, i) => {
      const j = (i + 1) % p.length;
      const here = s[i] * sign >= 0 ? [{ at, old: i as number | null }] : [];
      if (s[i] * s[j] >= 0) return here;
      const t = s[i] / (s[i] - s[j]);
      return [...here, { at: [at[0] + t * (p[j][0] - at[0]), at[1] + t * (p[j][1] - at[1])] as P, old: null }];
    }),
  );
}
