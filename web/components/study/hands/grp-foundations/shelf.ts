// Books on a shelf, and which arrangements some exchanges of two places reach.

import { upTo } from "./groups.ts";

export type Swap = [number, number];
/** The places in groups: two are together if a chain of allowed exchanges leads from one to the other. */
export function linked(n: number, swaps: Swap[]): number[][] {
  const home = upTo(n);
  for (const [i, j] of swaps) {
    const [a, b] = [home[i], home[j]];
    home.forEach((h, k) => h === b && (home[k] = a));
  }
  return [...new Set(home)].map((h) => upTo(n).filter((k) => home[k] === h));
}
/** How many arrangements are reached, and how many exchanges the furthest of them needs. */
export function reached(n: number, swaps: Swap[]): { count: number; far: number } {
  const start = upTo(n).join("");
  const seen = new Set([start]);
  let [now, far] = [[start], 0];
  for (;;) {
    const next: string[] = [];
    for (const s of now) for (const [i, j] of swaps) {
      const t = [...s];
      [t[i], t[j]] = [t[j], t[i]];
      const u = t.join("");
      if (!seen.has(u)) next.push(u), seen.add(u);
    }
    if (!next.length) return { count: seen.size, far };
    [now, far] = [next, far + 1];
  }
}
export const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));
