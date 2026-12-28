import { clamp } from "../numbers.ts";

/** What two bodies are after an invented collision: the first may have lost a piece that nobody counts. */
export interface End {
  m: number;
  v: [number, number];
}
/** Before the collision: the masses 3 and 1 with the velocities 1 and −1. */
export const BEGIN = { m: [3, 1], v: [1, -1] } as const;
const half = (m: readonly number[], v: readonly number[], u: number) => m.reduce((s, q, i) => s + (q * (v[i] + u) ** 2) / 2, 0);

/** The kinetic energy that is lost, for somebody in a boat with the velocity b: all velocities are smaller by b. */
export const loss = ({ m, v }: End, b: number) => half(BEGIN.m, BEGIN.v, -b) - half([m, 1], v, -b);
/** How much momentum is missing, and how much mass, both from the bank. */
export const missing = ({ m, v }: End) => ({ momentum: 2 - m * v[0] - v[1], mass: 3 - m });

/** Two balls, one on top of the other, arrive with the speed 1 at the ground. The lower one is k times as heavy.
 *  It leaves the floor with the speed a. Then the relative velocity of the balls comes back e times as large. */
export function stacked(k: number, a: number, e: number) {
  const c = (k * a - 1) / (k + 1);
  return { up: c + (e * k * (a + 1)) / (k + 1), low: c - (e * (a + 1)) / (k + 1) };
}

export const tidy = (v: number, step: number, lo: number, hi: number) => clamp(Math.round(v / step) * step, lo, hi);
