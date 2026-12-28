/* Subgroups killed by p, sorted by the rows of boxes that lose their last box. */
import type { Shape } from "./types.ts";

/** The pairs of a cut row and a row above it that is not cut. Each counts a factor p. */
export const pairs = (cut: number[]) => cut.flatMap((j) => Array.from({ length: j }, (_, i) => i).filter((i) => !cut.includes(i)).map((i) => [j, i] as [number, number]));
export const left = (shape: Shape, cut: number[]): Shape =>
  shape
    .map((r, i) => r - (cut.includes(i) ? 1 : 0))
    .sort((a, b) => b - a)
    .filter(Boolean);

/** The exponents of p for all choices of rows that leave the same type as this one. */
export function same(shape: Shape, cut: number[]) {
  const goal = String(left(shape, cut));
  const all = shape.reduce<number[][]>((sets, _, i) => sets.flatMap((s) => [s, [...s, i]]), [[]]);
  return all
    .filter((s) => s.length === cut.length && String(left(shape, s)) === goal)
    .map((s) => pairs(s).length)
    .sort((a, b) => a - b);
}
