// Right angles in the plane, exactly: perpendicular lines for a form, shadows, and lines through measured points.
import { QQ, q as Q, type Q as Ratio } from "../lin-shared/exact.ts";

export type P2 = [number, number];
/** A form by its table: b(v, w) is the sum of all v_i G_ij w_j. */
export type Gram = [P2, P2];
export const by = (G: Gram, v: P2, w: P2) => v[0] * (G[0][0] * w[0] + G[0][1] * w[1]) + v[1] * (G[1][0] * w[0] + G[1][1] * w[1]) || 0;
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** A direction by its shortest whole vector, which points to the right or straight up. */
export function short([x, y]: P2): P2 {
  const g = gcd(x, y) || 1;
  const s = x < 0 || (x === 0 && y < 0) ? -1 : 1;
  return [(s * x) / g || 0, (s * y) / g || 0];
}
/** The direction of all y with b(v, y) = 0, or null if these are all vectors. */
export function perp(G: Gram, v: P2): P2 | null {
  const [p, r] = [v[0] * G[0][0] + v[1] * G[1][0], v[0] * G[0][1] + v[1] * G[1][1]];
  return p || r ? short([-r, p]) : null;
}
/** w as a multiple of v and a rest that is perpendicular to v, or null if b(v, v) = 0. */
export function split(G: Gram, v: P2, w: P2): { c: Ratio; r: [Ratio, Ratio] } | null {
  const n = by(G, v, v);
  if (!n) return null;
  const c = Q(by(G, w, v), n);
  return { c, r: [0, 1].map((i) => QQ.add(Q(w[i]), QQ.neg(QQ.mul(c, Q(v[i]))))) as [Ratio, Ratio] };
}
export const USUAL: Gram = [[1, 0], [0, 1]];
export const dot = (v: P2, w: P2) => v[0] * w[0] + v[1] * w[1] || 0;
export const det = (v: P2, w: P2) => v[0] * w[1] - v[1] * w[0] || 0;
export const num = ([n, d]: Ratio) => n / d;
export const minus = (a: Ratio, b: Ratio) => QQ.add(a, QQ.neg(b));
export const squared = (a: Ratio) => QQ.mul(a, a);

/** The table of the projection onto the line of w along d, or null if d lies on this line. */
export function along(w: P2, d: P2): [Ratio, Ratio][] | null {
  const n = det(w, d);
  return n ? w.map((x): [Ratio, Ratio] => [Q(x * d[1], n), Q(-x * d[0], n)]) : null;
}
export const apply = (P: [Ratio, Ratio][], v: P2) => P.map(([a, b]) => QQ.add(QQ.mul(a, Q(v[0])), QQ.mul(b, Q(v[1])))) as [Ratio, Ratio];

/** Three ways to measure, by the square of the length. */
export const LONG: ((v: P2) => number)[] = [(v) => dot(v, v), (v) => Math.max(Math.abs(v[0]), Math.abs(v[1])) ** 2, (v) => (Math.abs(v[0]) + Math.abs(v[1])) ** 2];

export type Line = { c: Ratio; d: Ratio };
const sum = (l: Ratio[]) => l.reduce(QQ.add, Q(0));
/** Height of the point minus height of the line. */
export const errors = (pts: P2[], { c, d }: Line) => pts.map(([x, y]) => minus(Q(y), QQ.add(c, QQ.mul(d, Q(x)))));
export const cost = (pts: P2[], l: Line) => sum(errors(pts, l).map(squared));
/** The products of the errors with the column of ones and with the column of the x. */
export const tests = (pts: P2[], l: Line) => {
  const e = errors(pts, l);
  return [sum(e), sum(e.map((r, i) => QQ.mul(r, Q(pts[i][0]))))];
};
/** The best line, and the shortest pair (c, d) if there are many. */
export function best(pts: P2[]): Line {
  const n = pts.length;
  const [X, Y, XX, XY] = [0, 1, 2, 3].map((k) => pts.reduce((s, [x, y]) => s + [x, y, x * x, x * y][k], 0));
  const D = n * XX - X * X;
  if (D) return { c: Q(Y * XX - X * XY, D), d: Q(n * XY - X * Y, D) };
  const x = pts[0][0];
  return { c: Q(Y, n * (1 + x * x)), d: Q(Y * x, n * (1 + x * x)) };
}
/** The average of (x² - a - bx)² for x from -1 to 1. */
export const mean = (a: number, b: number) => 4 / 45 + (a - 1 / 3) ** 2 + (b * b) / 3;
