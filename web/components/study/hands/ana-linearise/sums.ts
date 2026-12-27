// The mathematics of the tools on derivatives: a square and its step, a wall over a parabola, walks in the fog, four corners, roads.
import { add, inverse, mul, size, times, type Four, type Pair } from "../ana-plane/two.ts";

/** (A + H)² sorted by size: the old value, what happens to the step, and the tiny rest. */
export const squared = (A: Four, H: Four) => ({ old: mul(A, A), step: add(mul(A, H), mul(H, A)), rest: mul(H, H), all: mul(add(A, H), add(A, H)) });
/** The number k with X = k H, if there is one. H is not 0. */
export function factor(X: Four, H: Four): number | null {
  const i = H.findIndex((h) => h !== 0);
  const k = X[i] / H[i];
  return X.every((x, j) => Math.abs(x - k * H[j]) < 1e-9) ? k : null;
}
/** What the inverse does after the step H, what the rule −A⁻¹HA⁻¹ says, and what it says with both factors on the left. */
export function inverted(A: Four, H: Four) {
  const [I, J] = [inverse(A), inverse(add(A, H))];
  if (!I || !J) return null;
  const rule = times(-1, mul(mul(I, H), I));
  const true_ = add(J, times(-1, I));
  return { I, rule, change: true_, left: times(-1, mul(mul(I, I), H)), error: size(add(true_, times(-1, rule))) };
}

/** Where the line through 0 with this angle in degrees meets the parabola y = x² again. Nothing for the two axes. */
export function wall(angle: number): { at: Pair; far: number } | null {
  const a = ((angle % 180) + 180) % 180;
  if (a === 0 || a === 90) return null;
  const x = Math.tan((a * Math.PI) / 180);
  return { at: [x, x * x], far: Math.abs(x) * Math.sqrt(1 + x * x) };
}
/** A whole or half angle whose line meets the wall inside the ring, near the middle of all that do. */
export function inside(ring: number): number {
  const x = Math.sqrt((Math.sqrt(1 + 4 * ring * ring) - 1) / 2);
  const most = (Math.atan(x) * 180) / Math.PI;
  const nice = Math.floor(most);
  return nice >= 1 ? nice : most / 2;
}

export interface Ground {
  name: string;
  height: (x: number, y: number) => number;
  /** The two slopes that the walks along the axes measure at 0. */
  slopes: Pair;
  /** The slope to the north at a place that is not 0. */
  north: (x: number, y: number) => number;
}
const r2 = (x: number, y: number) => x * x + y * y;
export const GROUNDS: Ground[] = [
  { name: "the tent’s", height: (x, y) => (r2(x, y) ? (x * y) / r2(x, y) : 0), slopes: [0, 0], north: (x, y) => (x * (x * x - y * y)) / r2(x, y) ** 2 },
  { name: "a crease", height: (x, y) => (r2(x, y) ? x ** 3 / r2(x, y) : 0), slopes: [1, 0], north: (x, y) => (-2 * x ** 3 * y) / r2(x, y) ** 2 },
  { name: "a saddle", height: (x, y) => x / 2 + y / 4 + x * y, slopes: [0.5, 0.25], north: (x) => 0.25 + x },
  { name: "a trembling one", height: (x) => (x ? x * x * Math.sin(1 / x) : 0), slopes: [0, 0], north: () => 0 },
];
/** The error of the promise of the two walks, divided by the length of the step. */
export function amiss(g: Ground, [h, k]: Pair): number {
  const l = Math.hypot(h, k);
  return l ? (g.height(h, k) - h * g.slopes[0] - k * g.slopes[1]) / l : 0;
}

/** The slope to the north on the second edge, where it differs most from the one at 0. */
export const farNorth = (g: Ground, [h, k]: Pair) =>
  Array.from({ length: 41 }, (_, i) => g.north(h, (k * i) / 40)).reduce((m, v) => (Math.abs(v - g.slopes[1]) > Math.abs(m - g.slopes[1]) ? v : m));

export type Table = [number, number, number, number];
/** Child and adult, short and long: the surcharge of the surcharge, both ways. */
export const surcharges = ([cs, cl, as, al]: Table) => ({ adult: [as - cs, al - cl], long: [cl - cs, al - as], both: al - cl - as + cs });

/** Δ(h, k)/(hk) at the corner (0, 0). */
export const CORNERS = [
  { name: "the function of the text", of: (h: number, k: number) => (h * h - k * k) / (h * h + k * k) },
  { name: "xy + x²y", of: (h: number) => 1 + h },
];

export interface Rule {
  name: string;
  /** What is gained on the straight way from P to Q. Nothing, if the rule does not hold on all of it. */
  gain: (p: Pair, q: Pair) => number | null;
}
const cross = ([a, b]: Pair, [c, d]: Pair) => a * d - b * c;
export const RULES: Rule[] = [
  { name: "−yh + xk", gain: cross },
  { name: "yh + xk", gain: ([a, b], [c, d]) => c * d - a * b },
];
/** The rule (−yh + xk)/(x² + y²) gains the angle under which one sees the way from 0. */
export const HOLE: Rule = {
  name: "(−yh + xk)/(x² + y²)",
  gain: (p, q) => {
    const [c, d] = [cross(p, q), p[0] * q[0] + p[1] * q[1]];
    return Math.abs(c) < 1e-9 && d < 1e-9 ? null : Math.atan2(c, d);
  },
};
/** All that is gained on a road of straight pieces. */
export function road(rule: Rule, points: Pair[]): { pieces: (number | null)[]; all: number | null } {
  const pieces = points.slice(1).map((q, i) => rule.gain(points[i], q));
  return { pieces, all: pieces.some((x) => x === null) ? null : pieces.reduce<number>((s, x) => s + x!, 0) };
}
