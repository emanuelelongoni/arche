import { inverse, reduce } from "./words.ts";

/** A matrix as [p, q, r, s], row by row. */
export type M = readonly [number, number, number, number];
export const ONE: M = [1, 0, 0, 1];
export const times = ([p, q, r, s]: M, [t, u, v, w]: M): M => [p * t + q * v, p * u + q * w, r * t + s * v, r * u + s * w];
/** The matrix of a letter; m is the number beside the diagonal. */
export const letter = (c: string, m: number): M => ({ a: [1, m, 0, 1], A: [1, -m, 0, 1], b: [1, 0, m, 1], B: [1, 0, -m, 1] })[c] as unknown as M;
export const value = (w: string, m: number): M => [...w].reduce<M>((g, c) => times(g, letter(c, m)), ONE);
export const RIDDLES = ["abaB", "BBabA", "AbaaB"];
/** Which letters have been put in front, the last one first; the word that is found when the identity is reached. */
export const found = (done: string) => reduce(inverse(done));
/** Where a column stands in the drawing: its direction is right, its distance grows slowly. */
export const seat = ([x, y]: readonly [number, number]): [number, number] => {
  const r = Math.hypot(x, y);
  const d = 34 + 26 * Math.log2(Math.max(r, 1));
  const s = Math.min(d, 138) / r;
  return [150 + x * s, 150 - y * s];
};
