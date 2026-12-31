// Points of the plane, their hulls and what holds them. Without React, so that a test can read it.

export type P = readonly [number, number];
export const cross = (a: P, b: P, c: P) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const dist2 = (a: P, b: P) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2;
const EPS = 1e-9;

/** Whole numbers c, not all 0, with the sum 0 and Σ cᵢpᵢ = 0, for four points with whole coordinates. */
export function relation(p: readonly P[]): number[] {
  const [a, b, c, d] = p;
  const r = [cross(b, c, d), -cross(a, c, d), cross(a, b, d), -cross(a, b, c)];
  if (r.some((x) => x)) return r;
  // All four on one line: three of them are enough.
  const far = p.find((q) => dist2(q, a) > 0) ?? a;
  const [s, t, u] = [a, b, c].map((q) => (q[0] - a[0]) * (far[0] - a[0]) + (q[1] - a[1]) * (far[1] - a[1]));
  const line = [t - u, u - s, s - t, 0];
  return line.some((x) => x) ? line : [1, -1, 0, 0];
}

export interface Disc {
  c: P;
  r: number;
  /** The points that hold it, and the weights with which its centre is their average. */
  by: number[];
  t: number[];
}
/** The smallest disc around finitely many points. It is held by one, two or three of them. */
export function smallest(p: readonly P[]): Disc {
  let best: Disc | undefined;
  const offer = (c: P, by: number[], t: number[]) => {
    const r2 = dist2(c, p[by[0]]);
    if (t.every((x) => x > EPS) && (!best || r2 < best.r ** 2 - EPS) && p.every((q) => dist2(q, c) <= r2 + EPS)) best = { c, r: Math.sqrt(r2), by, t };
  };
  p.forEach((q, i) => offer(q, [i], [1]));
  for (let i = 0; i < p.length; i++) for (let j = 0; j < i; j++) offer([(p[i][0] + p[j][0]) / 2, (p[i][1] + p[j][1]) / 2], [j, i], [0.5, 0.5]);
  for (let i = 0; i < p.length; i++)
    for (let j = 0; j < i; j++)
      for (let k = 0; k < j; k++) {
        const [a, b, c] = [p[k], p[j], p[i]];
        const [A, B, C] = [dist2(b, c), dist2(a, c), dist2(a, b)];
        const w = [A * (B + C - A), B * (A + C - B), C * (A + B - C)];
        const s = w[0] + w[1] + w[2];
        if (Math.abs(cross(a, b, c)) < EPS) continue;
        const t = w.map((x) => x / s);
        offer([t[0] * a[0] + t[1] * b[0] + t[2] * c[0], t[0] * a[1] + t[1] * b[1] + t[2] * c[1]], [k, j, i], t);
      }
  return best!;
}

/** The fewest points in a closed half-plane that contains c, and a direction in which it lies, in the middle of the widest gap between the directions at which the count changes. */
export function worst(c: P, p: readonly P[]): { n: number; u: P } {
  let best = { n: p.length + 1, u: [1, 0] as P, gap: 0 };
  const turn = 2 * Math.PI;
  const at = p.filter((q) => dist2(q, c) > 0).flatMap((q) => [1, -1].map((s) => (Math.atan2(q[1] - c[1], q[0] - c[0]) + (s * Math.PI) / 2 + turn) % turn));
  at.sort((a, b) => a - b);
  if (!at.length) at.push(0);
  at.forEach((a, i) => {
    const gap = (at[i + 1] ?? at[0] + turn) - a;
    if (gap < EPS) return;
    const u: P = [Math.cos(a + gap / 2), Math.sin(a + gap / 2)];
    const n = p.filter((x) => (x[0] - c[0]) * u[0] + (x[1] - c[1]) * u[1] >= -EPS * Math.hypot(x[0] - c[0], x[1] - c[1])).length;
    if (n < best.n || (n === best.n && gap > best.gap + EPS)) best = { n, u, gap };
  });
  return { n: best.n, u: best.u };
}

/** All places for which every closed half-plane that contains them has at least m of the points: a convex polygon, perhaps flat or empty. */
export function good(p: readonly P[], m: number): P[] {
  let area: P[] = [[-99, -99], [99, -99], [99, 99], [-99, 99]];
  for (const a of p)
    for (const b of p) {
      if (!dist2(a, b) || p.filter((q) => cross(a, b, q) < -EPS).length >= m) continue;
      const out: P[] = [];
      area.forEach((s, i) => {
        const t = area[(i + 1) % area.length];
        const [x, y] = [cross(a, b, s), cross(a, b, t)];
        if (x >= -EPS) out.push(s);
        if ((x < -EPS && y > EPS) || (x > EPS && y < -EPS)) out.push([s[0] + (x / (x - y)) * (t[0] - s[0]), s[1] + (x / (x - y)) * (t[1] - s[1])]);
      });
      area = out;
    }
  return area;
}

/** The point of a triangle nearest to 0, and the corners that are enough for it. All three if 0 lies in the triangle. */
export function nearest(t: readonly [P, P, P]): { z: P; by: number[] } {
  const o: P = [0, 0];
  const s = [cross(t[0], t[1], o), cross(t[1], t[2], o), cross(t[2], t[0], o)];
  if (Math.abs(cross(...t)) > EPS && (s.every((x) => x >= -EPS) || s.every((x) => x <= EPS))) return { z: o, by: [0, 1, 2] };
  let best: { z: P; by: number[] } | undefined;
  for (const [i, j] of [[0, 1], [1, 2], [0, 2]]) {
    const [a, b] = [t[i], t[j]];
    const l = dist2(a, b) ? Math.min(1, Math.max(0, (a[0] * (a[0] - b[0]) + a[1] * (a[1] - b[1])) / dist2(a, b))) : 0;
    const z: P = [a[0] + l * (b[0] - a[0]), a[1] + l * (b[1] - a[1])];
    if (!best || dist2(z, o) < dist2(best.z, o) - EPS) best = { z, by: l === 0 ? [i] : l === 1 ? [j] : [i, j] };
  }
  return best!;
}

/** Rounded such that "at most" and "at least" stay true on the screen. */
export const up = (v: number, n = 2) => Math.ceil(v * 10 ** n - 1e-7) / 10 ** n;
export const down = (v: number, n = 2) => Math.floor(v * 10 ** n + 1e-7) / 10 ** n;
