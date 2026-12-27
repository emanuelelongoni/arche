// Which maps of the plane carry one figure to another. All points have whole coordinates, so that lengths can be compared exactly.

export type Point = [number, number];
/** The square of a distance. */
export const far = (p: Point, q: Point) => (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2;
/** Twice the area of a triangle, with a sign. */
export const twice = ([p, q, r]: Point[]) => (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]);
export type Kinds = { distances: boolean; shapes: boolean; affine: boolean };

/** Two different points each. */
export const pairs = (f: Point[], g: Point[]): Kinds => ({ distances: far(f[0], f[1]) === far(g[0], g[1]), shapes: true, affine: true });
/** P, Q and P + t(Q − P) each, with P ≠ Q. */
export const onLines = (f: Point[], t: number, g: Point[], u: number): Kinds => ({ distances: t === u && far(f[0], f[1]) === far(g[0], g[1]), shapes: t === u, affine: t === u });
/** Triangles, corner by corner. The first one is not flat, and the corners of the second are different. */
export function triangles(f: Point[], g: Point[]): Kinds {
  if (!twice(g)) return { distances: false, shapes: false, affine: false };
  const sides = (h: Point[]) => [far(h[0], h[1]), far(h[1], h[2]), far(h[2], h[0])];
  const [a, b] = [sides(f), sides(g)];
  return { distances: a.every((v, i) => v === b[i]), shapes: a.every((v, i) => v * b[0] === b[i] * a[0]), affine: true };
}

/** Does the height from corner i of a triangle that is not flat run through the middle of the opposite side? */
export function heightIsMedian(t: Point[], i: number) {
  const [a, b] = [far(t[i], t[(i + 1) % 3]), far(t[i], t[(i + 2) % 3])];
  return Math.abs(a - b) < 1e-9 * (a + b);
}
/** The part of a line through p in direction v that lies in a box. */
export function across([x, y]: Point, [a, b]: Point, [w, h]: Point): Point[] {
  let [lo, hi] = [-Infinity, Infinity];
  for (const [p, v, m] of [[x, a, w], [y, b, h]]) if (Math.abs(v) > 1e-9) [lo, hi] = [Math.max(lo, Math.min(-p / v, (m - p) / v)), Math.min(hi, Math.max(-p / v, (m - p) / v))];
  return [lo, hi].map((k) => [Math.round((x + k * a) * 10) / 10, Math.round((y + k * b) * 10) / 10]);
}
