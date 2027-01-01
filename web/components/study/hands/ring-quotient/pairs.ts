// The ring F[X]/(X² + cX + d) over the remainders by a prime p. An element a + bx is the pair [a, b].
import { mod, upTo } from "./integers.ts";

export type Pair = [number, number];
export type Rule = { p: number; c: number; d: number };
export const times = ({ p, c, d }: Rule, [a, b]: Pair, [s, t]: Pair): Pair => [mod(a * s - d * b * t, p), mod(a * t + b * s - c * b * t, p)];
export const plus = (p: number, [a, b]: Pair, [s, t]: Pair): Pair => [mod(a + s, p), mod(b + t, p)];
/** Every element, those with b = 0 first. */
export const elements = (p: number): Pair[] => upTo(p).flatMap((b) => upTo(p).map((a): Pair => [a, b]));
export const same = (y: Pair, z: Pair) => y[0] === z[0] && y[1] === z[1];
export const isZero = (y: Pair) => same(y, [0, 0]);
export const inverseOf = (r: Rule, y: Pair) => elements(r.p).find((z) => same(times(r, y, z), [1, 0]));
/** An element other than 0 whose product with y is 0. */
export const partner = (r: Rule, y: Pair) => elements(r.p).find((z) => !isZero(z) && isZero(times(r, y, z)));
/** The roots of X² + cX + d among the remainders. */
export const rootsBelow = ({ p, c, d }: Rule) => upTo(p).filter((t) => mod(t * t + c * t + d, p) === 0);
/** Exchange x with the other root, which is -c - x. */
export const exchange = ({ p, c }: Rule, [a, b]: Pair): Pair => [mod(a - b * c, p), mod(-b, p)];
/** The sum and the product of an element and its partner under the exchange. Both are constants. */
export const sumAndProduct = (r: Rule, y: Pair) => [plus(r.p, y, exchange(r, y))[0], times(r, y, exchange(r, y))[0]];
export const show = ([a, b]: Pair) => (!b ? `${a}` : `${a ? `${a} + ` : ""}${b === 1 ? "" : b}x`);
