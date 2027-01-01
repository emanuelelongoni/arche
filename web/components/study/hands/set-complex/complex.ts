// Complex numbers as pairs: products, directions that are known exactly, and walks that turn.
import { gcd } from "../numbers.ts";

export type Pair = [number, number];
export const times = ([a, b]: Pair, [c, d]: Pair): Pair => [a * c - b * d, a * d + b * c];
export const degrees = ([a, b]: Pair) => (Math.atan2(b, a) * 180) / Math.PI;

/** Whether w, given in fifths, leads from one whole point to another. */
export const lead = (w5: Pair, from: Pair, to: Pair) => times(w5, from).every((v, i) => v === 5 * to[i]);

/** A product of three whole points in the closed first quarter: the sum of their angles, and which multiple of 45° it is, if it is one. */
export function measured(z: [Pair, Pair, Pair]) {
  const product = times(times(z[0], z[1]), z[2]);
  const sum = z.reduce((s, p) => s + degrees(p), 0);
  const [x, y] = product;
  const exact = x === 0 || y === 0 || Math.abs(x) === Math.abs(y);
  const near = Math.round(sum / 45) * 45;
  return { product, sum, near, exact, close: !exact && Math.abs(sum - near) < 0.5 };
}

/** After how many steps a walk with a turn by k/n of a whole turn is home, and how often it has turned round. Null: it never turns. */
export const home = (k: number, n: number) => (k % n ? { steps: n / gcd(k, n), rounds: k / gcd(k, n) } : null);

/** The points of a walk of m steps of length 1. After each step one turns by so many degrees. */
export function walk(turn: number, m: number): Pair[] {
  const out: Pair[] = [[0, 0]];
  for (let i = 0; i < m; i++) {
    const a = ((i * turn) % 360) * (Math.PI / 180);
    const [x, y] = out[i];
    out.push([x + Math.cos(a), y + Math.sin(a)]);
  }
  return out;
}

/** The one point that z ↦ uz + 1 leaves in its place, if u has the length 1 and is not 1. All corners of the walk are equally far from it. */
export const centre = (turn: number): Pair | null => (turn % 360 ? [0.5, 0.5 / Math.tan((turn * Math.PI) / 360)] : null);

/** The arrows from the middle of a ring with n places to the loaded ones, one after the other. The ring is balanced if the last point is 0 again. */
export function load(places: number[], n: number) {
  const ends = places.reduce<Pair[]>((w, k) => [...w, [w[w.length - 1][0] + Math.cos((2 * Math.PI * k) / n), w[w.length - 1][1] + Math.sin((2 * Math.PI * k) / n)]], [[0, 0]]);
  const [x, y] = ends[ends.length - 1];
  return { ends, sum: [x, y] as Pair, balanced: places.length > 0 && Math.hypot(x, y) < 1e-9 };
}

const sign = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);
/** a + bi, as one writes it by hand. */
export function written([a, b]: Pair): string {
  const [x, y] = [a + 0, b + 0];
  const i = Math.abs(y) === 1 ? "i" : `${Math.abs(y)}i`;
  if (!y) return sign(x);
  if (!x) return (y < 0 ? "−" : "") + i;
  return `${sign(x)} ${y < 0 ? "−" : "+"} ${i}`;
}
