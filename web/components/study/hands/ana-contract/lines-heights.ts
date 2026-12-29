// Landscapes with their partial derivatives, and the real roots of t^3 + pt + c.
import type { Box, Vec } from "../contours";

export type Land = { name: string; says: string; f: (x: number, y: number) => number; fx: (x: number, y: number) => number; fy: (x: number, y: number) => number; box: Box; step: number; begin: Vec; heights: number[] };
export const LANDS: Land[] = [
  { name: "the map", says: "x³ + y³ − 3xy", f: (x, y) => x ** 3 + y ** 3 - 3 * x * y, fx: (x, y) => 3 * x * x - 3 * y, fy: (x, y) => 3 * y * y - 3 * x, box: { x: [-2, 2.4], y: [-2, 2.4] }, step: 0.1, begin: [0.7, 1.5], heights: [-8, -5, -3, -1.5, -0.6, 0, 1, 2.5, 5, 9] },
  { name: "a circle", says: "x² + y² − 1", f: (x, y) => x * x + y * y - 1, fx: (x) => 2 * x, fy: (_, y) => 2 * y, box: { x: [-2, 2], y: [-2, 2] }, step: 0.1, begin: [0.6, 0.8], heights: [-0.75, 0, 1.25, 3] },
  { name: "y³ − x", says: "y³ − x", f: (x, y) => y ** 3 - x, fx: () => -1, fy: (_, y) => 3 * y * y, box: { x: [-2, 2], y: [-2, 2] }, step: 0.1, begin: [0, 0], heights: [-3, -2, -1, 0, 1, 2, 3] },
  { name: "y³ − x³", says: "y³ − x³", f: (x, y) => y ** 3 - x ** 3, fx: (x) => -3 * x * x, fy: (_, y) => 3 * y * y, box: { x: [-2, 2], y: [-2, 2] }, step: 0.1, begin: [0, 0], heights: [-6, -3, -1, 0, 1, 3, 6] },
];
/** The line x³ + y³ = 3xy as one path that goes through (0, 0) twice, drawn by the direction in which one looks from there. A net of squares would cut its crossing open. */
export const crossing = (steps = 400): Vec[] =>
  Array.from({ length: steps - 1 }, (_, k) => {
    const a = (-0.25 + (k + 1) / steps) * Math.PI;
    const [c, s] = [Math.cos(a), Math.sin(a)];
    const r = (3 * c * s) / (c ** 3 + s ** 3);
    return [r * c, r * s];
  });
export const small = (v: number) => Math.abs(v) < 1e-9;
/** For which unknown the theorem lets one solve near a point. */
export const solvable = (l: Land, [x, y]: Vec) => ({ y: !small(l.fy(x, y)), x: !small(l.fx(x, y)) });

export type Root = { t: number; speed: number | null };
/** The real roots of t^3 + pt + c, from the least to the largest, each once, with the speed at which it moves if c grows. No speed at a multiple root. */
export function roots(p: number, c: number): Root[] {
  const disc = -4 * p ** 3 - 27 * c * c;
  let all: number[];
  if (Math.abs(disc) < 1e-6) all = p === 0 ? [0] : [(3 * c) / p, (-3 * c) / (2 * p)];
  else if (disc > 0) {
    const r = 2 * Math.sqrt(-p / 3);
    const a = Math.acos(Math.min(1, Math.max(-1, ((3 * c) / (2 * p)) * Math.sqrt(-3 / p)))) / 3;
    all = [0, 1, 2].map((k) => r * Math.cos(a - (2 * Math.PI * k) / 3));
  } else {
    const w = Math.sqrt((c * c) / 4 + p ** 3 / 27);
    const u = Math.cbrt(c > 0 ? -c / 2 - w : -c / 2 + w);
    all = [u - p / (3 * u)];
  }
  return all.sort((a, b) => a - b).map((t) => ({ t, speed: Math.abs(3 * t * t + p) < 1e-4 ? null : -1 / (3 * t * t + p) }));
}
/** The value of c > 0 at which two roots meet, for p < 0. */
export const meeting = (p: number) => 2 * Math.sqrt((-p / 3) ** 3);
