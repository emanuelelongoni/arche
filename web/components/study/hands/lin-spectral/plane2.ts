// Matrices of size two in turned orthonormal bases, roots, order, and turns of space.
import { send, unit, type Map2, type Vec } from "../lin-svd/plane.ts";

/** The matrix (a b; b c). */
export type Sym = { a: number; b: number; c: number };
export const wide = ({ a, b, c }: Sym): Map2 => ({ a, b, c: b, d: c });
export const flip = ({ a, b, c, d }: Map2): Map2 => ({ a, b: c, c: b, d });
export const times = (m: Map2, n: Map2): Map2 => ({ a: m.a * n.a + m.b * n.c, b: m.a * n.b + m.b * n.d, c: m.c * n.a + m.d * n.c, d: m.c * n.b + m.d * n.d });
export const minus = (m: Map2, n: Map2): Map2 => ({ a: m.a - n.a, b: m.b - n.b, c: m.c - n.c, d: m.d - n.d });
/** M*M = MM* for a real matrix, seen from its entries. */
export const normal = (m: Map2) => {
  const s = minus(times(flip(m), m), times(m, flip(m)));
  return [s.a, s.b, s.c, s.d].every((x) => Math.abs(x) < 1e-9);
};
/** The larger and the smaller eigenvalue, and the angle of an eigenvector for the larger one, in degrees from -90 to 90. */
export function axes({ a, b, c }: Sym) {
  const r = Math.hypot(a - c, 2 * b) / 2;
  return { big: (a + c) / 2 + r, small: (a + c) / 2 - r, at: (Math.atan2(2 * b, a - c) * 90) / Math.PI, all: r < 1e-9 };
}
/** The matrix of m in the orthonormal basis that is turned by an angle. */
export function turned(m: Map2, deg: number): Map2 {
  const [e, f] = [unit(deg), unit(deg + 90)];
  const [x, y] = [send(m, e), send(m, f)];
  const p = (u: Vec, v: Vec) => u[0] * v[0] + u[1] * v[1];
  return { a: p(x, e), b: p(y, e), c: p(x, f), d: p(y, f) };
}
/** The angles, from 0 to 179 degrees and exactly, at which the first basis vector is an eigenvector. Empty if there is none, null if all are. */
export function triangles(m: Map2): number[] | null {
  // The lower left entry is ((c - b) + (c + b) cos 2t + (d - a) sin 2t) / 2.
  const [k, p, q] = [m.c - m.b, m.c + m.b, m.d - m.a];
  const r = Math.hypot(p, q);
  if (r < 1e-12) return Math.abs(k) < 1e-12 ? null : [];
  const x = -k / r;
  if (Math.abs(x) > 1 + 1e-12) return [];
  const [mid, off] = [Math.atan2(q, p), Math.acos(Math.max(-1, Math.min(1, x)))];
  const all = [mid + off, mid - off].map((t) => ((((t * 90) / Math.PI) % 180) + 180) % 180);
  return Math.abs(all[0] - all[1]) < 1e-9 ? [all[0]] : all;
}
/** p(A) for a symmetric A, by its eigenvalues. */
export function through({ a, b, c }: Sym, p: (x: number) => number): Sym {
  const { big, small, all } = axes({ a, b, c });
  if (all) return { a: p(big), b: 0, c: p(big) };
  // The line through the two values, as a polynomial of degree one.
  const s = (p(big) - p(small)) / (big - small);
  const o = p(big) - s * big;
  return { a: s * a + o, b: s * b, c: s * c + o };
}
export const root = (m: Sym) => through(m, (x) => Math.sqrt(Math.max(0, x)));
/** Is n - m positive? Up to rounding. */
export const below = (m: Sym, n: Sym) => axes({ a: n.a - m.a, b: n.b - m.b, c: n.c - m.c }).small > -1e-9;

// Turns of space.
export type V3 = [number, number, number];
export type M3 = [V3, V3, V3];
export const turn = (axis: 0 | 1 | 2, deg: number): M3 => {
  const [c, s] = unit(deg).map((x) => (Math.abs(x) < 1e-12 ? 0 : Math.abs(Math.abs(x) - 1) < 1e-12 ? Math.sign(x) : x));
  const [j, k] = [(axis + 1) % 3, (axis + 2) % 3];
  const m = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] as M3;
  m[axis][axis] = 1;
  m[j][j] = m[k][k] = c;
  m[k][j] = s;
  m[j][k] = -s;
  return m;
};
export const after = (B: M3, A: M3) => B.map((r) => [0, 1, 2].map((j) => r[0] * A[0][j] + r[1] * A[1][j] + r[2] * A[2][j])) as M3;
export const put = (A: M3, v: V3) => A.map((r) => r[0] * v[0] + r[1] * v[1] + r[2] * v[2]) as V3;
/** The unit vector about which A turns counterclockwise by an angle from 0 to 180 degrees, or null for the identity. */
export function axisOf(A: M3): { u: V3; deg: number } | null {
  const w: V3 = [A[2][1] - A[1][2], A[0][2] - A[2][0], A[1][0] - A[0][1]];
  const l = Math.hypot(...w);
  const deg = (Math.atan2(l, A[0][0] + A[1][1] + A[2][2] - 1) * 180) / Math.PI;
  if (deg < 1e-6) return null;
  if (l > 1e-7) return { u: w.map((x) => x / l || 0) as V3, deg };
  // Half a turn: A + 1 is twice the projection onto the axis.
  const col = [0, 1, 2].map((j) => A.map((r, i) => r[j] + (i === j ? 1 : 0)) as V3).sort((a, b) => Math.hypot(...b) - Math.hypot(...a))[0];
  const n = Math.hypot(...col);
  return { u: col.map((x) => x / n || 0) as V3, deg: 180 };
}

/** For the function whose square is a tent of the height 1/h over [m - h, m + h]: the integral of t f², and the norm of tf - xf. */
export const tent = (m: number, h: number, x: number) => ({ mean: m, off: Math.sqrt((h * h) / 6 + (m - x) ** 2) });
