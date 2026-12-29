import type { P } from "./joints.ts";

/** A mountain with its summit at (0.1, 0.55), in metres of height, and a path that is the graph of a function. */
export const height = (x: number, y: number) => 2400 - 400 * ((x - 0.1) ** 2 / 2.25 + (y - 0.55) ** 2);
export const rise = (x: number, y: number): P => [(-800 * (x - 0.1)) / 2.25, -800 * (y - 0.55)];
export const path = (x: number) => -0.42 + 0.42 * Math.sin(1.7 * x + 0.5);
export const along = (x: number): P => {
  const m = 0.42 * 1.7 * Math.cos(1.7 * x + 0.5);
  const l = Math.hypot(1, m);
  return [1 / l, m / l];
};
/** The angle in degrees between the path and the contour line, from 0 to 90. */
export function angle(x: number) {
  const [p, q] = rise(x, path(x));
  const [u, v] = along(x);
  return (Math.asin(Math.min(1, Math.abs(p * u + q * v) / Math.hypot(p, q))) * 180) / Math.PI;
}
/** Metres of height for each unit of the way. */
export const steep = (x: number) => {
  const [p, q] = rise(x, path(x));
  const [u, v] = along(x);
  return p * u + q * v;
};
/** The point with x <= p and y <= q that is nearest to the tree, and the prices of the two fences for the square of the distance. */
export function meadow([a, b]: P, p: number, q: number) {
  const at: P = [Math.min(a, p), Math.min(b, q)];
  return { at, prices: [2 * Math.max(0, a - p), 2 * Math.max(0, b - q)] as P, least: (a - at[0]) ** 2 + (b - at[1]) ** 2 };
}
