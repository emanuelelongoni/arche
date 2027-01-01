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

/** How many degrees a walk of m steps with this turn has turned past a number of whole turns, or, if negative, how many are missing. */
export const past = (turn: number, m: number) => ((m * turn + 180) % 360) - 180;
/** Whether a walk is nearer to home after m steps than after any smaller number of steps. */
export const record = (turn: number, m: number) => Array.from({ length: m - 1 }, (_, i) => i + 1).every((j) => Math.abs(past(turn, m)) < Math.abs(past(turn, j)));

/** The arrows from the middle of a ring with n places to the loaded ones, one after the other. The ring is balanced if the last point is 0 again. */
export function load(places: number[], n: number) {
  const ends = places.reduce<Pair[]>((w, k) => [...w, [w[w.length - 1][0] + Math.cos((2 * Math.PI * k) / n), w[w.length - 1][1] + Math.sin((2 * Math.PI * k) / n)]], [[0, 0]]);
  const [x, y] = ends[ends.length - 1];
  return { ends, sum: [x, y] as Pair, balanced: places.length > 0 && Math.hypot(x, y) < 1e-9 };
}

/** a + bi, as one writes it by hand. `num` writes a number that is not negative. */
export function written([x, y]: Pair, num: (v: number) => string = String): string {
  const sign = (v: number) => (v < 0 ? "−" : "") + num(Math.abs(v));
  const i = Math.abs(y) === 1 ? "i" : `${num(Math.abs(y))}i`;
  if (!y) return sign(x);
  if (!x) return (y < 0 ? "−" : "") + i;
  return `${sign(x)} ${y < 0 ? "−" : "+"} ${i}`;
}
