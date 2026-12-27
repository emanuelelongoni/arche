// The country with a way out at infinity, and a well for three villages.
import type { Vec } from "../contours";

export const country = (x: number, y: number) => x * x + y * y * (1 - x) ** 3;
/** Where the ground to the right of x = 1 is highest, for a fixed y ≠ 0, and how high. */
export function wall(y: number) {
  const d = (1 + Math.sqrt(1 + 6 * y * y)) / (3 * y * y);
  return { x: 1 + d, height: country(1 + d, y) };
}

export const dist = (a: Vec, b: Vec) => Math.hypot(a[0] - b[0], a[1] - b[1]);
export const pipes = (all: Vec[], x: Vec) => all.reduce((s, p) => s + dist(p, x), 0);
/** The sum of the unit vectors from x to the villages that are not at x: the way in which the strings pull. */
export function pull(all: Vec[], x: Vec): Vec {
  const out: Vec = [0, 0];
  for (const p of all) {
    const d = dist(p, x);
    if (d < 1e-9) continue;
    out[0] += (p[0] - x[0]) / d;
    out[1] += (p[1] - x[1]) / d;
  }
  return out;
}
/** A place with the shortest pipes: a village, if the others pull no harder than it holds, or else the place where the pulls add up to 0. */
export function best(all: Vec[]): { at: Vec; village: number } {
  const v = all.findIndex((p) => Math.hypot(...pull(all, p)) <= all.filter((q) => dist(p, q) < 1e-9).length + 1e-9);
  if (v >= 0) return { at: all[v], village: v };
  let x: Vec = [all.reduce((s, p) => s + p[0], 0) / all.length, all.reduce((s, p) => s + p[1], 0) / all.length];
  for (let k = 0; k < 4000; k++) {
    let [w, a, b] = [0, 0, 0];
    for (const p of all) {
      const d = Math.max(dist(p, x), 1e-12);
      w += 1 / d;
      a += p[0] / d;
      b += p[1] / d;
    }
    const next: Vec = [a / w, b / w];
    const moved = dist(next, x);
    x = next;
    if (moved < 1e-13) break;
  }
  return { at: x, village: -1 };
}
/** The angle between the pipes to two villages, in degrees. */
export function angle(x: Vec, p: Vec, q: Vec) {
  const [a, b] = [dist(p, x), dist(q, x)];
  if (a < 1e-9 || b < 1e-9) return null;
  const c = ((p[0] - x[0]) * (q[0] - x[0]) + (p[1] - x[1]) * (q[1] - x[1])) / (a * b);
  return (Math.acos(Math.min(1, Math.max(-1, c))) * 180) / Math.PI;
}
