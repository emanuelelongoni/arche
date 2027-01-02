// Areas with a sign in the plane, and slides.

export type P2 = [number, number];
/** The area of the parallelogram with the sides v and w, with its sign. */
export const area = (v: P2, w: P2) => v[0] * w[1] - v[1] * w[0];
export const plus = (v: P2, w: P2, c = 1): P2 => [v[0] + c * w[0], v[1] + c * w[1]];
export const isZero = (v: P2) => Math.hypot(...v) < 1e-9;

/** The vector v, slid along its own line in the direction of w to the place nearest to `to`. It snaps to where it is upright or flat, if that is within `snap`. */
export function slide(v: P2, w: P2, to: P2, snap: number, far: number): P2 {
  const l = w[0] ** 2 + w[1] ** 2;
  if (l < 1e-12) return v;
  const at = (c: number): P2 => plus(v, w, c).map((x) => (Math.abs(x) < 1e-9 ? 0 : x)) as P2;
  const c = ((to[0] - v[0]) * w[0] + (to[1] - v[1]) * w[1]) / l;
  const good = [0, 1].filter((i) => Math.abs(w[i]) > 1e-9).map((i) => -v[i] / w[i]);
  const near = good.filter((g) => Math.abs(g - c) * Math.sqrt(l) < snap).sort((a, b) => Math.abs(a - c) - Math.abs(b - c))[0];
  const out = at(near ?? c);
  return Math.max(...out.map(Math.abs)) > far ? v : out;
}
/** Whether two sides, not 0, are those of a rectangle with v flat (`flat`) or with v upright (`upright`). */
export const rectangle = (v: P2, w: P2) => (isZero(v) || isZero(w) ? null : v[1] === 0 && w[0] === 0 ? "flat" : v[0] === 0 && w[1] === 0 ? "upright" : null);

/** The map with the columns (a, c) and (b, d). */
export type Map2 = { a: number; b: number; c: number; d: number };
export const send = ({ a, b, c, d }: Map2, [x, y]: P2): P2 => [a * x + b * y, c * x + d * y];
export const det = ({ a, b, c, d }: Map2) => a * d - b * c;
