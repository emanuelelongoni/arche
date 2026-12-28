// A field in the plane with given zeros, as a product of z − a and of conjugates of z − b, and how far its arrow turns along a circle.
import type { Point } from "../top-singular/turns.ts";

export type Zero = { at: Point; sign: 1 | -1 };
export type Ring = { at: Point; r: number };

/** The arrow at p, with the length 1, or nothing at a zero. Points are given on a picture, where down is plus; arrows have up as plus. */
export function arrow(zeros: readonly Zero[], [x, y]: Point): Point | null {
  let [a, b] = [1, 0];
  for (const { at, sign } of zeros) {
    const [c, d] = [x - at[0], sign * (at[1] - y)];
    const l = Math.hypot(c, d);
    if (!l) return null;
    [a, b] = [(a * c - b * d) / l, (a * d + b * c) / l];
  }
  return [a, b];
}
/** The point of the ring after the part t of the way, against the clock, beginning on the right. */
export const on = ({ at, r }: Ring, t: number): Point => [at[0] + r * Math.cos(2 * Math.PI * t), at[1] - r * Math.sin(2 * Math.PI * t)];
/** By how many turns the arrow has turned after each step around the ring, beginning with 0. */
export function turned(zeros: readonly Zero[], ring: Ring, steps = 360) {
  let sum = 0;
  let last = arrow(zeros, on(ring, 0)) ?? [1, 0];
  return [
    0,
    ...Array.from({ length: steps }, (_, i) => {
      const next = arrow(zeros, on(ring, (i + 1) / steps)) ?? last;
      sum += Math.atan2(last[0] * next[1] - last[1] * next[0], last[0] * next[0] + last[1] * next[1]) / (2 * Math.PI);
      last = next;
      return sum;
    }),
  ];
}
/** The zeros inside the ring. */
export const inside = (zeros: readonly Zero[], { at, r }: Ring) => zeros.filter((z) => Math.hypot(z.at[0] - at[0], z.at[1] - at[1]) < r);
/** How near the ring comes to a zero. */
export const gap = (zeros: readonly Zero[], { at, r }: Ring) => Math.min(Infinity, ...zeros.map((z) => Math.abs(Math.hypot(z.at[0] - at[0], z.at[1] - at[1]) - r)));
