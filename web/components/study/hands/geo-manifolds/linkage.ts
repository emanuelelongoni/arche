// The positions of four bars with the lengths a (crank), b (coupler), c (second arm) and d (frame), as closed curves of pairs of angles.
import type { Point } from "../top-singular/turns.ts";

export type Bars = readonly [a: number, b: number, c: number, d: number];
/** The angles of the crank and of the second arm, in radians. */
export type Place = [number, number];
const HALF = 60;
const acos = (v: number) => Math.acos(Math.min(1, Math.max(-1, v)));

/** The distances from the end of the crank to the far end of the frame that each of the two triangles allows. */
export const reach = ([a, b, c, d]: Bars) => ({ first: [Math.abs(a - d), a + d], second: [Math.abs(b - c), b + c] });
/** Is there a sum of the lengths with signs that is 0? */
export const flat = ([a, b, c, d]: Bars) => [1, -1].some((i) => [1, -1].some((j) => [1, -1].some((k) => a + i * b + j * c + k * d === 0)));
/** The free ends of the crank and of the second arm, with up as plus. */
export const ends = ([a, , c, d]: Bars, [t, u]: Place): [Point, Point] => [
  [a * Math.cos(t), a * Math.sin(t)],
  [d + c * Math.cos(u), c * Math.sin(u)],
];
function at([a, b, c, d]: Bars, s: number, up: number, side: number): Place {
  const t = up * acos((a * a + d * d - s * s) / (2 * a * d));
  const from = Math.atan2(a * Math.sin(t), a * Math.cos(t) - d);
  return [t, from + side * acos((c * c + s * s - b * b) / (2 * c * s))];
}
/** The closed curves of positions: none, one or two, and for two equal kites one more. */
export function curves(bars: Bars): Place[][] {
  const { first, second } = reach(bars);
  const [lo, hi] = [Math.max(first[0], second[0]), Math.min(first[1], second[1])];
  if (lo > hi) return [];
  const kite = !lo && !first[0] && !second[0];
  const [low, high] = [kite ? [-1, -1] : first[0] >= second[0] ? [-1, 1] : [1, -1], first[1] <= second[1] ? [-1, 1] : [1, -1]];
  const been = new Set<string>();
  const all: Place[][] = [];
  for (const start of [[1, 1], [1, -1], [-1, 1]]) {
    if (been.has(start.join())) continue;
    const line: Place[] = [];
    let [i, j] = start;
    do {
      for (const by of [low, high]) {
        been.add([i, j].join());
        for (let k = 0; k < HALF; k++) {
          const x = Math.cos((Math.PI * (by === low ? k : HALF - k)) / HALF);
          line.push(at(bars, Math.max((lo + hi) / 2 + ((hi - lo) / 2) * x, 1e-4), i, j));
        }
        [i, j] = [i * by[0], j * by[1]];
      }
    } while (i !== start[0] || j !== start[1]);
    all.push(line);
  }
  return kite ? [...all, Array.from({ length: 4 * HALF }, (_, k): Place => [0, (Math.PI * k) / (2 * HALF)])] : all;
}
/** How far two positions are apart, as angles without full turns. */
export const apart = (p: Place, q: Place) => Math.hypot(...p.map((v, i) => Math.atan2(Math.sin(v - q[i]), Math.cos(v - q[i]))));
/** The line from p to q, measured against the direction with the angle t: 0 if they are parallel, 1 if they are at right angles. */
export const slant = ([p, q]: readonly [Point, Point], t: number) => Math.abs((q[0] - p[0]) * Math.sin(t) - (q[1] - p[1]) * Math.cos(t)) / Math.hypot(q[0] - p[0], q[1] - p[1]);
