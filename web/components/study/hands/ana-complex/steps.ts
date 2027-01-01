// Complex numbers as pairs, linear maps of the plane as ah + b·(h reflected), and functions with their two parts at each point.
import { num, type Pair } from "../ana-plane/two.ts";

export const times = ([a, b]: Pair, [c, d]: Pair): Pair => [a * c - b * d, a * d + b * c];
export const over = (z: Pair, w: Pair): Pair => {
  const r = w[0] ** 2 + w[1] ** 2;
  return times(z, [w[0] / r, -w[1] / r]);
};
export const plus = ([a, b]: Pair, [c, d]: Pair): Pair => [a + c, b + d];
export const bar = ([a, b]: Pair): Pair => [a, -b];
export const long = ([a, b]: Pair) => Math.hypot(a, b);
export const at = (degrees: number, r = 1): Pair => [r * Math.cos((degrees * Math.PI) / 180), r * Math.sin((degrees * Math.PI) / 180)];
export const degrees = ([a, b]: Pair) => (Math.atan2(b, a) * 180) / Math.PI;

/** Two decimals, and more for a small number, so that it is not taken for 0. Below 1e-9 it is an error of rounding. */
const decimals = (v: number) => (Math.abs(v) < 1e-9 || Math.abs(v) >= 0.1 ? 2 : Math.ceil(-Math.log10(Math.abs(v))) + 2);
/** Is something left out with so many decimals? */
export const rough = (v: number, digits = decimals(v)) => Math.abs(v - Number(v.toFixed(digits))) > 1e-9;
export const fine = (v: number) => num(v, decimals(v));
/** A number in words: with "about" where the decimals shown are not all of it. */
export const about = (v: number, digits = decimals(v)) => (rough(v, digits) ? "about " : "") + num(v, digits);

export const twoParts = (a: Pair, b: Pair, h: Pair) => plus(times(a, h), times(b, bar(h)));

export interface Fn {
  name: string;
  of: (z: Pair) => Pair;
  /** The two numbers a and b of the derivative at z as a map of the plane, or null where there is none. */
  parts: (z: Pair) => [Pair, Pair] | null;
}
const square = (z: Pair) => times(z, z);
const scale = (t: number, [a, b]: Pair): Pair => [t * a, t * b];
const e = ([x, y]: Pair): Pair => [Math.exp(x) * Math.cos(y), Math.exp(x) * Math.sin(y)];
const none = ([a, b]: Pair) => a === 0 && b === 0;
/** z³ divided by the square of its mirror image, which is z⁵/|z|⁴. */
const five = (z: Pair): Pair => (none(z) ? [0, 0] : over(times(square(z), z), square(bar(z))));
export const FNS: Fn[] = [
  { name: "z²", of: square, parts: (z) => [scale(2, z), [0, 0]] },
  { name: "eᶻ", of: e, parts: (z) => [e(z), [0, 0]] },
  { name: "z² z̄", of: (z) => times(square(z), bar(z)), parts: (z) => [[2 * long(z) ** 2, 0], square(z)] },
  { name: "z⁵⁄|z|⁴", of: five, parts: (z) => (none(z) ? null : [scale(3, over(square(z), square(bar(z)))), scale(-2, over(times(square(z), z), times(square(bar(z)), bar(z))))]) },
];

/** What the step rh becomes, divided by r. */
export function seen(f: Fn, z: Pair, h: Pair, r: number): Pair {
  const [p, q] = [f.of(plus(z, scale(r, h))), f.of(z)];
  return [(p[0] - q[0]) / r, (p[1] - q[1]) / r];
}
