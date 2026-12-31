// Complex numbers as pairs: products, directions that are known exactly, and walks that turn.
import { gcd } from "../numbers.ts";

export type Pair = [number, number];
export const times = ([a, b]: Pair, [c, d]: Pair): Pair => [a * c - b * d, a * d + b * c];
export const degrees = ([a, b]: Pair) => (Math.atan2(b, a) * 180) / Math.PI;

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

const sign = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);
/** a + bi, as one writes it by hand. */
export function written([a, b]: Pair): string {
  const [x, y] = [a + 0, b + 0];
  const i = Math.abs(y) === 1 ? "i" : `${Math.abs(y)}i`;
  if (!y) return sign(x);
  if (!x) return (y < 0 ? "−" : "") + i;
  return `${sign(x)} ${y < 0 ? "−" : "+"} ${i}`;
}
