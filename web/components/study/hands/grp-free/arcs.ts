import { partner } from "./words.ts";

/** Directions in the plane as angles from 0 to π. The matrix a stretches by 3 along 0 and presses by 3 along π/2; b does the same with π/4 and 3π/4. */
export const T = 0.36;
const AXIS: Record<string, number> = { a: 0, b: Math.PI / 4, A: Math.PI / 2, B: (3 * Math.PI) / 4 };
/** The arc of a letter: its middle and half of its width. */
export const arc = (c: string): [number, number] => [AXIS[c] - Math.atan(T), AXIS[c] + Math.atan(T)];
/** What a letter does with a direction. */
export const push = (c: string, t: number) => {
  const s = t - AXIS[c];
  const k = Math.floor(s / Math.PI + 0.5);
  return AXIS[c] + k * Math.PI + Math.atan2(Math.sin(s - k * Math.PI) / 9, Math.cos(s - k * Math.PI));
};
/** The arc of a word: the arc of its last letter, moved by all letters before it. */
export const arcOf = (w: string): [number, number] => [...w.slice(0, -1)].reverse().reduce<[number, number]>(([p, q], c) => [push(c, p), push(c, q)], arc(w.at(-1)!));
export const next = (w: string) => [..."abAB"].filter((c) => !w || c !== partner(w.at(-1)!));
/** All reduced words with n letters. */
export const words = (n: number): string[] => (n ? words(n - 1).flatMap((w) => next(w).map((c) => w + c)) : [""]);
