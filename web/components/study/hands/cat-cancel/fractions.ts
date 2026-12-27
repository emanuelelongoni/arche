// The fractions 2^i 3^j, and what the values of F at some of them decide, if F(xy) = F(x) + F(y) and all values are integers.

export type Point = [number, number];
const cross = ([a, b]: Point, [c, d]: Point) => a * d - b * c;
const none = ([a, b]: Point) => !a && !b;
/** On how many independent ones the told points lie: 0, 1 or 2. */
export function rank(told: Point[]): 0 | 1 | 2 {
  const one = told.find((p) => !none(p));
  return !one ? 0 : told.some((p) => cross(one, p)) ? 2 : 1;
}
/**
 * Whether the value at p follows. It does exactly if some power of p, with an exponent that is not 0, is a product of powers of the told ones:
 * otherwise there is an F that is 0 at all of these and not at p.
 */
export function decided(told: Point[], p: Point): boolean {
  if (none(p)) return true;
  const r = rank(told);
  return r === 2 || (r === 1 && !cross(told.find((q) => !none(q))!, p));
}
export const F = ([i, j]: Point) => i + 5 * j;
/** The fraction as two whole numbers. */
export const parts = ([i, j]: Point): [number, number] => [2 ** Math.max(i, 0) * 3 ** Math.max(j, 0), 2 ** Math.max(-i, 0) * 3 ** Math.max(-j, 0)];
