// Maps of the plane, given by the rows (a b) and (c d), and three ways to measure a vector.
import { dec } from "../numbers.ts";

export type Four = [number, number, number, number];
export type Pair = [number, number];

export const ONE: Four = [1, 0, 0, 1];
export const add = (A: Four, B: Four) => A.map((x, i) => x + B[i]) as Four;
export const times = (t: number, A: Four) => A.map((x) => t * x) as Four;
/** First B, then A. */
export const mul = ([a, b, c, d]: Four, [p, q, r, s]: Four): Four => [a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s];
export const apply = ([a, b, c, d]: Four, [x, y]: Pair): Pair => [a * x + b * y, c * x + d * y];
export const det = ([a, b, c, d]: Four) => a * d - b * c;
export const trace = ([a, , , d]: Four) => a + d;
export const inverse = (A: Four): Four | null => (Math.abs(det(A)) < 1e-12 ? null : times(1 / det(A), [A[3], -A[1], -A[2], A[0]]));
export const same = (A: number[], B: number[]) => A.every((x, i) => Math.abs(x - B[i]) < 1e-9);
/** With two decimals at most, and none that is not needed. */
export const num = (v: number, digits = 2) => dec(v, digits).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
/** The largest size of an entry. */
export const size = (A: number[]) => Math.max(...A.map(Math.abs));

/** e to the power of A. A is a number s plus a map B with trace 0, and B² is the number −det B. */
export function exp(A: Four): Four {
  const s = trace(A) / 2;
  const B = add(A, times(-s, ONE));
  const q = -det(B);
  const r = Math.sqrt(Math.abs(q));
  const [c, k] = r < 1e-6 ? [1, 1] : q > 0 ? [Math.cosh(r), Math.sinh(r) / r] : [Math.cos(r), Math.sin(r) / r];
  return times(Math.exp(s), add(times(c, ONE), times(k, B)));
}

export interface Length {
  name: string;
  of: (v: Pair) => number;
  /** The norm of the measurement with these two coefficients. */
  dual: (f: Pair) => number;
  /** The corners of the ball of radius 1, or none where it is round. */
  corners: Pair[] | null;
}
const largest = ([a, b]: Pair) => Math.max(Math.abs(a), Math.abs(b));
const sum = ([a, b]: Pair) => Math.abs(a) + Math.abs(b);
const straight = ([a, b]: Pair) => Math.hypot(a, b);
export const LARGEST: Length = { name: "the largest entry", of: largest, dual: sum, corners: [[1, 1], [-1, 1], [-1, -1], [1, -1]] };
export const SUM: Length = { name: "the sum of the entries", of: sum, dual: largest, corners: [[1, 0], [0, 1], [-1, 0], [0, -1]] };
export const STRAIGHT: Length = { name: "the usual length", of: straight, dual: straight, corners: null };

const ROUND = Array.from({ length: 73 }, (_, i): Pair => [Math.cos((i * Math.PI) / 36), Math.sin((i * Math.PI) / 36)]);
/** The points of the ball's edge, closed. */
export const edge = (l: Length): Pair[] => (l.corners ? [...l.corners, l.corners[0]] : ROUND);

/** The norm of a map, if both sides are measured in the same way. */
export function norm([a, b, c, d]: Four, l: Length): number {
  if (l === LARGEST) return Math.max(sum([a, b]), sum([c, d]));
  if (l === SUM) return Math.max(sum([a, c]), sum([b, d]));
  const all = a * a + b * b + c * c + d * d;
  return Math.sqrt((all + Math.sqrt(Math.max(0, all * all - 4 * (a * d - b * c) ** 2))) / 2);
}

/** The two ends of the segment of all honest measurements that show the full length of x. x is not 0. */
export function best([x, y]: Pair, l: Length): [Pair, Pair] {
  const [s, t] = [Math.sign(x), Math.sign(y)];
  if (l === LARGEST) return Math.abs(Math.abs(x) - Math.abs(y)) < 1e-9 ? [[s, 0], [0, t]] : Math.abs(x) > Math.abs(y) ? [[s, 0], [s, 0]] : [[0, t], [0, t]];
  if (l === SUM) return x === 0 ? [[-1, t], [1, t]] : y === 0 ? [[s, -1], [s, 1]] : [[s, t], [s, t]];
  const r = Math.hypot(x, y);
  return [[x / r, y / r], [x / r, y / r]];
}

/** The shortest of all x − t u: its length, and between which two numbers t may lie. u is not 0. */
export function nearest(x: Pair, u: Pair, l: Length): { length: number; from: number; to: number } {
  const at = (t: number) => l.of([x[0] - t * u[0], x[1] - t * u[1]]);
  if (l === STRAIGHT) {
    const t = (x[0] * u[0] + x[1] * u[1]) / (u[0] ** 2 + u[1] ** 2);
    return { length: at(t), from: t, to: t };
  }
  // Along the line the length is made of straight pieces, so the least one is found at a bend.
  const bends = [x[0] / u[0], x[1] / u[1], (x[0] - x[1]) / (u[0] - u[1]), (x[0] + x[1]) / (u[0] + u[1])].filter(Number.isFinite);
  const length = Math.min(...bends.map(at));
  const good = bends.filter((t) => at(t) < length + 1e-9);
  return { length, from: Math.min(...good), to: Math.max(...good) };
}
