// Planes in space and the points in which three of them meet. Without React, so that a test can read it.

export type Q = readonly [number, number, number];
/** The plane of the points x with u·x = c. */
export type Plane = readonly [Q, number];
const dot = (a: Q, b: Q) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const times = (a: Q, b: Q): Q => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const mix = (...t: [number, Q][]): Q => [0, 1, 2].map((k) => t.reduce((s, [c, q]) => s + c * q[k], 0)) as unknown as Q;

/** Any three have exactly one common point, and no four have one. */
export const PLANES: Plane[] = [
  [[-0.1, -1, -0.1], 0.2],
  [[0.1, -0.2, 1], 0.2],
  [[1, -0.4, 0.5], 0.5],
  [[0.4, 0.6, 0.4], 0.7],
  [[0.8, -1, -0.2], 1],
  [[-0.6, -0.1, 0.4], 0.8],
];

export function joints(E: readonly Plane[]) {
  const points: Q[] = [];
  const lines: { p: Q; d: Q; on: number[] }[] = [];
  for (let i = 0; i < E.length; i++)
    for (let j = 0; j < i; j++) {
      const [[a, s], [b, t]] = [E[i], E[j]];
      const raw = times(a, b);
      const n = dot(raw, raw);
      const p = mix([s / n, times(b, raw)], [t / n, times(raw, a)]);
      const d = mix([1 / Math.sqrt(n), raw]);
      const on = E.flatMap(([u, c], k) => (k === i || k === j ? [] : [(c - dot(u, p)) / dot(u, d)]));
      lines.push({ p, d, on });
      E.forEach(([u, c], k) => k < j && points.push(mix([1, p], [(c - dot(u, p)) / dot(u, d), d])));
    }
  return { lines, points };
}
