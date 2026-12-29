import { fractions } from "./shares.ts";

/** The usual distance and the new one on the line without 0. */
export const usual = (x: number, y: number) => Math.abs(x - y);
export const climb = (x: number, y: number) => Math.abs(1 / Math.abs(x) - 1 / Math.abs(y));

/** What the nth wall adds to the distance of two irrational numbers, for the fractions from 0 to 1 on their list. */
export function terms(x: number, y: number, count: number) {
  return fractions(count).map(([p, q], i) => ({ p, q, weight: 2 ** -(i + 1), jump: Math.min(1, Math.abs(1 / Math.abs(x - p / q) - 1 / Math.abs(y - p / q))) }));
}
export const GOALS = [
  { name: "one half", x: 1 / 2, hole: true, step: Math.SQRT2 / 6 },
  { name: "two thirds", x: 2 / 3, hole: true, step: Math.SQRT2 / 8 },
  { name: "the root of one half", x: Math.SQRT1_2, hole: false, step: Math.SQRT2 / 7 },
] as const;
/** A sequence of irrational numbers that tends to the goal: at each step the difference is halved. */
export const member = (goal: { x: number; step: number }, k: number) => goal.x - goal.step / 2 ** k;
