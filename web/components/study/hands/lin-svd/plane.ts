// Linear maps of the plane, as the images (a, c) and (b, d) of the two basis vectors.

export type Map2 = { a: number; b: number; c: number; d: number };
export type Vec = [number, number];
export const send = ({ a, b, c, d }: Map2, [x, y]: Vec): Vec => [a * x + b * y, c * x + d * y];
export const unit = (deg: number): Vec => [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
export const dot = (u: Vec, v: Vec) => u[0] * v[0] + u[1] * v[1];
/** The entries of the matrix whose rows and columns are the inner products of the images: p, q, q, r. */
export const products = (m: Map2) => ({ p: m.a * m.a + m.c * m.c, q: m.a * m.b + m.c * m.d, r: m.b * m.b + m.d * m.d });
/** Every cross stays a cross: the images of the basis vectors are perpendicular and equally long. */
export const everyCross = (m: Map2) => Math.abs(products(m).q) < 1e-9 && Math.abs(products(m).p - products(m).r) < 1e-9;
/** The angle of a longest image, from -90 (not included) to 90 degrees. */
export const longest = (m: Map2) => (Math.atan2(2 * products(m).q, products(m).p - products(m).r) * 90) / Math.PI;
/** The two singular values, the larger one first. */
export function singular(m: Map2): [number, number] {
  const { p, q, r } = products(m);
  const s = Math.sqrt((p + r + Math.hypot(p - r, 2 * q)) / 2);
  return [s, s ? Math.abs(m.a * m.d - m.b * m.c) / s : 0];
}
/** The real eigenvalues, the one with the larger absolute value first, or none. */
export function eigen(m: Map2): number[] {
  const [t, det] = [m.a + m.d, m.a * m.d - m.b * m.c];
  const disc = t * t - 4 * det;
  if (disc < -1e-9) return [];
  const w = Math.sqrt(Math.max(0, disc));
  return [(t + w) / 2, (t - w) / 2].sort((x, y) => Math.abs(y) - Math.abs(x));
}
/** The direction of an eigenvector, or null if every vector is one. */
export function eigenvector(m: Map2, l: number): Vec | null {
  const v: Vec = Math.hypot(m.b, l - m.a) > 1e-6 ? [m.b, l - m.a] : [l - m.d, m.c];
  const n = Math.hypot(...v);
  return n < 1e-6 ? null : [v[0] / n, v[1] / n];
}
