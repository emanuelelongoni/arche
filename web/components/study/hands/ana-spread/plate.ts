// A square plate at rest. How much each of its sides counts at a point: the temperature there if this side is at 1 and the others at 0.
const TERMS = 41;
/** For the upper side of the unit square, at (x, y). */
export function above(x: number, y: number): number {
  if (y <= 0 || x <= 0 || x >= 1) return 0;
  if (y >= 1) return 1;
  let s = 0;
  for (let n = 1; n <= 2 * TERMS; n += 2) {
    const q = n * Math.PI;
    // sinh(q y) / sinh(q), without large numbers
    s += (4 / q) * Math.sin(q * x) * Math.exp(q * (y - 1)) * ((1 - Math.exp(-2 * q * y)) / (1 - Math.exp(-2 * q)));
  }
  return s;
}
/** Above, right, below, left. The point must lie inside. */
export const shares = (x: number, y: number): [number, number, number, number] => [above(x, y), above(1 - y, x), above(1 - x, 1 - y), above(y, 1 - x)];
export const warmth = (sides: number[], x: number, y: number) => shares(x, y).reduce((s, k, i) => s + k * sides[i], 0);
