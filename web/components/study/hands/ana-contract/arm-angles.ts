// An arm with two parts of length 1. Angles in radians: a at the shoulder, b at the elbow, 0 when it is stretched.
import type { Vec } from "../contours";

export const elbow = ([a]: Vec): Vec => [Math.cos(a), Math.sin(a)];
export const hand = ([a, b]: Vec): Vec => [Math.cos(a) + Math.cos(a + b), Math.sin(a) + Math.sin(a + b)];
/** The derivative at two angles, by rows. Its determinant is sin b. */
export const slope = ([a, b]: Vec): [Vec, Vec] => [
  [-Math.sin(a) - Math.sin(a + b), -Math.sin(a + b)],
  [Math.cos(a) + Math.cos(a + b), Math.cos(a + b)],
];
export const off = (at: Vec, to: Vec) => Math.hypot(to[0] - hand(at)[0], to[1] - hand(at)[1]);

/** The angles after 0, 1, …, n corrections, always with the inverse of the derivative at the beginning. Empty if there is no such inverse. */
export function corrections(from: Vec, to: Vec, n: number): Vec[] {
  const [[p, q], [r, s]] = slope(from);
  const det = p * s - q * r;
  if (Math.abs(det) < 1e-9) return [];
  const out = [from];
  for (let k = 0; k < n; k++) {
    const x = out[k];
    const [ex, ey] = [to[0] - hand(x)[0], to[1] - hand(x)[1]];
    out.push([x[0] + (s * ex - q * ey) / det, x[1] + (p * ey - r * ex) / det]);
  }
  return out;
}
/** Whether 400 corrections bring the hand to the place, and if so to which side the elbow is bent there. */
export function comes(from: Vec, to: Vec): "same" | "other" | "no" {
  const all = corrections(from, to, 400);
  const last = all.at(-1);
  if (!last || !(off(last, to) < 1e-7)) return "no";
  return Math.sin(last[1]) * Math.sin(from[1]) < -1e-9 ? "other" : "same";
}
/** How far the elbow must turn from the bend b (0 to pi) to change the distance of the hand from the shoulder by e, or null if no bend does. */
export function turnFor(b: number, e: number): number | null {
  const want = Math.cos(b / 2) + e / 2;
  return want > 1 || want < 0 ? null : 2 * Math.acos(want) - b;
}
