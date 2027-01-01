// Tables of four numbers, and the letter F that they move.
export type Point = [number, number];
/** The rows of the table are a, b and c, d. Its columns are the images of (1, 0) and (0, 1). */
export type Table = [number, number, number, number];

export const ONE: Table = [1, 0, 0, 1];
export const apply = ([a, b, c, d]: Table, [x, y]: Point): Point => [a * x + b * y, c * x + d * y];
/** First the second table, then the first one. */
export const product = ([a, b, c, d]: Table, [p, q, r, s]: Table): Table => [a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s];
export const factor = ([a, b, c, d]: Table) => a * d - b * c;
export const same = (s: Table, t: Table) => s.every((v, i) => Math.abs(v - t[i]) < 1e-9);
/** Are the two tables equal up to half a turn, without being equal? */
export const opposite = (s: Table, t: Table) => !same(s, t) && s.every((v, i) => Math.abs(v + t[i]) < 1e-9);

/** If the signed area changes its sign while one goes straight from the first table to the second, the table on the way at which the sheet is flat; the second table itself, if it is flat. Only one column may differ, so that the area changes evenly. */
export function flatBetween(s: Table, t: Table): Table | null {
  const [k, m] = [factor(s), factor(t)];
  if (!m) return t;
  if (!k || k * m > 0) return null;
  const at = k / (k - m);
  return s.map((v, i) => v + at * (t[i] - v)) as Table;
}

/** The foot of the perpendicular from q to the line of p, as a multiple of p; the number p · q; and the signed length of the shadow. */
export function shadow(p: Point, q: Point) {
  const dot = p[0] * q[0] + p[1] * q[1];
  const long = Math.hypot(...p);
  return { dot, long, t: dot / (long * long), length: dot / long };
}

/** Three strokes, each a list of points. */
export const F: Point[][] = [
  [[0, 0], [0, 3], [2, 3]],
  [[0, 2], [1, 2]],
];
/** The same letter, smaller, so that two moves still fit into a small picture. */
export const SMALL: Point[][] = F.map((s) => s.map(([x, y]) => [x * 0.6, y * 0.67] as Point));
