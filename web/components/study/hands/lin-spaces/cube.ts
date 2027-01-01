export type V3 = [number, number, number];
/** The eight corners of the cube, by their coordinates. */
export const CORNERS: V3[] = Array.from({ length: 8 }, (_, i) => [(i >> 2) & 1, (i >> 1) & 1, i & 1]);
export const EDGES = CORNERS.flatMap((u, i) => CORNERS.flatMap((v, j) => (i < j && u.reduce((s, x, k) => s + Math.abs(x - v[k]), 0) === 1 ? [[i, j]] : [])));

export const cross = (u: V3, v: V3): V3 => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
export const inner = (u: number[], v: number[]) => u.reduce((s, x, i) => s + x * v[i], 0);
/** Two points look the same along w if their difference is a multiple of w. With w = 0 only equal points do. */
export const same = (u: V3, v: V3, w: V3) => {
  const d = u.map((x, i) => x - v[i]) as V3;
  return w.some(Boolean) ? cross(d, w).every((x) => !x) : d.every((x) => !x);
};
/** The corners in groups: in each group those that look the same along w. */
export function groups(w: V3) {
  const out: number[][] = [];
  CORNERS.forEach((c, i) => {
    const g = out.find(([j]) => same(CORNERS[j], c, w));
    if (g) g.push(i);
    else out.push([i]);
  });
  return out;
}
const long = (v: number[]) => Math.hypot(...v);
/** Two perpendicular directions of the picture plane, for somebody who looks along w. The third axis points up where it can. */
export function plane(w: V3): [number[], number[]] {
  const n = w.map((x) => x / long(w)) as V3;
  const up: V3 = Math.abs(n[2]) > 0.999 ? [0, 1, 0] : [0, 0, 1];
  const v = up.map((x, i) => x - inner(up, n) * n[i]);
  const e = v.map((x) => x / long(v)) as V3;
  // Look from the side to which w points, so that the picture is not mirrored.
  return [cross(e, n), e];
}
