import { cross, type Vec } from "./lattices.ts";

/** An integer matrix of size two, by rows. */
export type Two = readonly [Vec, Vec];
export const A: Two = [[0, -5], [1, 0]];
export const B: Two = [[-1, -3], [2, 1]];
export const image = (m: Two, v: Vec): Vec => [m[0][0] * v[0] + m[0][1] * v[1], m[1][0] * v[0] + m[1][1] * v[1]];
export const area = (m: Two, v: Vec) => cross(v, image(m, v));
const mul = (a: Two, b: Two): Two => a.map((r) => [r[0] * b[0][0] + r[1] * b[1][0], r[0] * b[0][1] + r[1] * b[1][1]]) as unknown as Two;

/** Changes of the basis, by the new basis vectors as columns, with the inverse. */
export const CHANGES: { name: string; to: Two; back: Two }[] = [
  { name: "second + first", to: [[1, 1], [0, 1]], back: [[1, -1], [0, 1]] },
  { name: "second − first", to: [[1, -1], [0, 1]], back: [[1, 1], [0, 1]] },
  { name: "first + second", to: [[1, 0], [1, 1]], back: [[1, 0], [-1, 1]] },
  { name: "first − second", to: [[1, 0], [-1, 1]], back: [[1, 0], [1, 1]] },
  { name: "−first", to: [[-1, 0], [0, 1]], back: [[-1, 0], [0, 1]] },
];
/** The same map in the new basis. */
export const rebase = (m: Two, i: number): Two => mul(CHANGES[i].back, mul(m, CHANGES[i].to));

/** The vector with the smallest area. The form of m has the discriminant −20 and is reduced step by step, as Gauss did. */
export function least(m: Two): { v: Vec; size: number } {
  let v: Vec = [1, 0];
  let w: Vec = [0, 1];
  const q = (x: Vec) => Math.abs(area(m, x));
  for (;;) {
    if (q(w) < q(v)) [v, w] = [w, v];
    const tries = [-1, 1].map((k): Vec => [w[0] + k * v[0], w[1] + k * v[1]]);
    const next = tries.find((x) => q(x) < q(w));
    if (!next) break;
    w = next;
  }
  if (v[0] < 0 || (!v[0] && v[1] < 0)) v = [-v[0] || 0, -v[1] || 0];
  return { v, size: q(v) };
}
