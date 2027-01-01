// Actions on the points of the plane with whole coordinates and on clocks, and walks, for the readings on first modules.
import { divides, gcd, mod, upTo } from "../ring-quotient/integers.ts";

export type Pair = [number, number];
/** Whether a ring that acts on the pairs of integers can bring v to w: integers, Gaussian integers, pairs, matrices. */
export const REACH: ((v: Pair, w: Pair) => boolean)[] = [
  ([x, y], [p, q]) => p * y === q * x && (x ? p % x === 0 : y ? q % y === 0 : !p && !q),
  ([x, y], [p, q]) => {
    const n = x * x + y * y;
    return n ? (p * x + q * y) % n === 0 && (q * x - p * y) % n === 0 : !p && !q;
  },
  ([x, y], [p, q]) => divides(Math.abs(x), p) && divides(Math.abs(y), q),
  ([x, y], [p, q]) => divides(gcd(x, y), p) && divides(gcd(x, y), q),
];
/** One step: add the quarter turn to the point. */
export const spin = ([x, y]: Pair): Pair => [x - y, x + y];

/** The multiplications on the clock with n hours that give −1 when done twice. */
export const turns = (n: number) => upTo(n).filter((k) => mod(k * k + 1, n) === 0);

/** The least r ≥ 1 for which rx is 0 modulo n. */
export const period = (x: number, n: number) => n / gcd(n, x);
export const lap = (x: number, n: number) => upTo(period(x, n)).map((r) => mod(r * x, n));
