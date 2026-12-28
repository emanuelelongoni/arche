// A star with tips along the streets and the diagonals: (a, 0), (c, c), (0, b), (-d, d) and their opposites.
// They are steps on squared paper, and the closed line through them may be the edge of the unit ball of a length.

export type Vec = [number, number];
/** a, c, b, d: how far the tips are, 0 for none. */
export type Star = [number, number, number, number];
const WAYS: Vec[] = [
  [1, 0],
  [1, 1],
  [0, 1],
  [-1, 1],
];
/** All tips, with their opposites, in the order in which one meets them on the way round. */
export const tips = (s: Star): Vec[] => [1, -1].flatMap((o) => WAYS.flatMap(([x, y], i): Vec[] => (s[i] ? [[(o * x * s[i]) || 0, (o * y * s[i]) || 0]] : [])));
const cross = (v: Vec, w: Vec) => v[0] * w[1] - v[1] * w[0];
const minus = (v: Vec, w: Vec): Vec => [v[0] - w[0], v[1] - w[1]];

/** The size of v for a closed line of corners round 0: how far the line must be stretched from 0 to pass through v. */
export function size(corners: Vec[], v: Vec): number {
  if (!v[0] && !v[1]) return 0;
  for (let i = 0; i < corners.length; i++) {
    const [p, q] = [corners[i], corners[(i + 1) % corners.length]];
    const c = cross(p, q);
    if (c <= 0) continue;
    const [s, t] = [cross(v, q) / c, cross(p, v) / c];
    if (s >= -1e-12 && t >= -1e-12) return s + t;
  }
  return Infinity;
}
/** The corners of the convex hull: the tips without those that lie inside the straight line between their neighbours, or on it. */
export function hull(corners: Vec[]): Vec[] {
  let out = corners;
  for (;;) {
    const n = out.length;
    if (n <= 4) return out;
    const i = out.findIndex((p, k) => cross(minus(p, out[(k + n - 1) % n]), minus(out[(k + 1) % n], p)) <= 1e-9);
    if (i < 0) return out;
    const [x, y] = out[i];
    // The opposite tip goes with it.
    out = out.filter(([u, v]) => !(u === x && v === y) && !(u === -x && v === -y));
  }
}
/** A dent: two tips whose sum is longer than both together, with the size of the sum. */
export function dent(corners: Vec[]): { v: Vec; w: Vec; sum: number } | null {
  let worst: { v: Vec; w: Vec; sum: number } | null = null;
  for (const v of corners)
    for (const w of corners) {
      if (cross(v, w) <= 0) continue;
      const sum = size(corners, [v[0] + w[0], v[1] + w[1]]);
      if (sum > 2 + 1e-9 && (!worst || sum > worst.sum + 1e-9)) worst = { v, w, sum };
    }
  return worst;
}
/** The edge of the ball, measured with its own length, divided by the diameter 2. */
export const ownPi = (h: Vec[]) => h.reduce((s, p, i) => s + size(h, minus(h[(i + 1) % h.length], p)), 0) / 2;
/** The best numbers with c(|x| + |y|) <= size <= C(|x| + |y|). */
export const between = (h: Vec[]) => ({ c: 1 / Math.max(...h.map(([x, y]) => Math.abs(x) + Math.abs(y))), C: Math.max(size(h, [1, 0]), size(h, [0, 1])) });

/** The places that one can reach with at most n steps to the tips. */
export function reached(s: Star, n: number): Vec[] {
  const steps = tips(s);
  const key = (x: number, y: number) => (x + 64) * 128 + y + 64;
  const seen = new Set([key(0, 0)]);
  const all: Vec[] = [[0, 0]];
  let edge = all;
  for (let k = 0; k < n; k++) {
    const next: Vec[] = [];
    for (const [x, y] of edge)
      for (const [u, v] of steps) {
        const at = key(x + u, y + v);
        if (!seen.has(at)) {
          seen.add(at);
          next.push([x + u, y + v]);
        }
      }
    all.push(...next);
    edge = next;
  }
  return all;
}
/** A number as a fraction with a denominator up to 200. All sizes here are such fractions. */
export function fraction(v: number): [number, number] {
  let d = 1;
  while (d < 200 && Math.abs(v * d - Math.round(v * d)) > 1e-9) d++;
  return [Math.round(v * d), d];
}
