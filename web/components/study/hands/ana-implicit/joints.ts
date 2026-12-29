export type P = [number, number];
/** Where the elbow and the hand are, for an arm of two parts of length 1. */
export const elbow = (a: number): P => [Math.cos(a), Math.sin(a)];
export const hand = ([a, b]: P): P => [Math.cos(a) + Math.cos(a + b), Math.sin(a) + Math.sin(a + b)];
/** The matrix of the derivative, row by row. */
export const slope = ([a, b]: P): [P, P] => [
  [-Math.sin(a) - Math.sin(a + b), -Math.sin(a + b)],
  [Math.cos(a) + Math.cos(a + b), Math.cos(a + b)],
];
/** One correction: the turns that would remove the error if the derivative at the position `at` were right everywhere. Null if it cannot be inverted. */
export function correct(x: P, at: P, y: P): P | null {
  const [[p, q], [r, s]] = slope(at);
  const n = p * s - q * r;
  if (Math.abs(n) < 0.02) return null;
  const h = hand(x);
  const [u, v] = [y[0] - h[0], y[1] - h[1]];
  return [x[0] + (s * u - q * v) / n, x[1] + (-r * u + p * v) / n];
}
export const off = (x: P, y: P) => Math.hypot(hand(x)[0] - y[0], hand(x)[1] - y[1]);
/** How far the elbow bends, in degrees, if the hand is pulled back by e towards the shoulder and the elbow was bent by b. */
export const bend = (b: number, e: number) => ((2 * Math.acos(Math.cos(b / 2) - e / 2) - b) * 180) / Math.PI;
