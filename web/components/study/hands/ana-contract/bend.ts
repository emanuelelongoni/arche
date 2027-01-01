// The lens of the text, p -> p - |p|²p/9 on the unit disc, and the walk that undoes it.

import type { Vec } from "./copier.ts";
export const long = ([x, y]: Vec) => Math.hypot(x, y);
export const lens = (p: Vec): Vec => p.map((c) => c - (long(p) ** 2 * c) / 9) as Vec;
/** The guesses from 0 on. Ends with the first guess outside of the disc, or when nothing changes any more. */
export function guesses(y: Vec): { walk: Vec[]; left: boolean } {
  const walk: Vec[] = [[0, 0]];
  while (walk.length < 200) {
    const p = walk.at(-1)!;
    const next = p.map((c, i) => y[i] + (long(p) ** 2 * c) / 9) as Vec;
    walk.push(next);
    if (long(next) > 1 + 1e-12) return { walk, left: true };
    if (Math.hypot(next[0] - p[0], next[1] - p[1]) < 1e-12) break;
  }
  return { walk, left: false };
}
