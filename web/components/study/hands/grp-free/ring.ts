import { inverse, partner, reduce } from "./words.ts";
import { peel } from "./roots.ts";

export const PUZZLES: [string, string][] = [["aabb", "Babbab"], ["abab", "aabb"], ["abAB", "baBA"], ["Ababa", "bba"]];
/** The places i at which a bead lies beside its inverse, the last one also beside the first. */
export const clashes = (w: string) => (w.length < 2 ? [] : [...w].flatMap((c, i) => (w[(i + 1) % w.length] === partner(c) ? [i] : [])));
export const take = (w: string, i: number) => (i === w.length - 1 ? w.slice(1, -1) : w.slice(0, i) + w.slice(i + 2));
export const turned = (w: string, k: number) => w.slice(k) + w.slice(0, k);
/** An element g with u = g·v·g⁻¹, or null if there is none. */
export const link = (u: string, v: string): string | null => {
  const [[p, c], [q, d]] = [peel(u), peel(v)];
  if (c.length !== d.length) return null;
  for (let k = 0; k < Math.max(1, c.length); k++) if (turned(c, k) === d) return reduce(p + c.slice(0, k) + inverse(q));
  return null;
};
