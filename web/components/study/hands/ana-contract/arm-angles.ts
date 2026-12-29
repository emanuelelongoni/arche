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
export const MANY = 400;
/** Whether MANY corrections bring the hand to the place up to 1e-7, and if so to which side the elbow is bent there. "open" is not "never": some sequences need more corrections than this. */
export function comes(from: Vec, to: Vec): "same" | "other" | "open" {
  const all = corrections(from, to, MANY);
  const last = all.at(-1);
  if (!last || !(off(last, to) < 1e-7)) return "open";
  return Math.sin(last[1]) * Math.sin(from[1]) < -1e-9 ? "other" : "same";
}
/** The places of the hand for all angles that differ by at most e from the given ones, as outlines. The square of angles is cut where the arm is stretched or folded, because there the map folds the square over. All outlines run round the same way, so that filling them gives all these places. */
export function reachable([a, b]: Vec, e: number): Vec[][] {
  const cuts = [b - e, ...[0, Math.PI].filter((c) => c > b - e + 1e-9 && c < b + e - 1e-9), b + e];
  const line = (p: Vec, q: Vec) => Array.from({ length: 9 }, (_, i) => hand([p[0] + ((q[0] - p[0]) * i) / 8, p[1] + ((q[1] - p[1]) * i) / 8]));
  return cuts.slice(1).map((hi, i) => {
    const lo = cuts[i];
    const [k, l, m, n]: Vec[] = [[a - e, lo], [a + e, lo], [a + e, hi], [a - e, hi]];
    const round = [...line(k, l), ...line(l, m), ...line(m, n), ...line(n, k)];
    return Math.sin((lo + hi) / 2) < 0 ? round.reverse() : round;
  });
}
/** How far the elbow must turn from the bend b (0 to pi) to change the distance of the hand from the shoulder by e, or null if no bend does. */
export function turnFor(b: number, e: number): number | null {
  const want = Math.cos(b / 2) + e / 2;
  return want > 1 || want < 0 ? null : 2 * Math.acos(want) - b;
}
