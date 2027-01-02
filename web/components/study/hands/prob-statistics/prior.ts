import { last } from "../prob-evidence/table.ts";

export type Shape = "even" | "falling";
/** The old weights of the sizes from `from` to `to`, with the sum 1. */
export function before(shape: Shape, from: number, to: number) {
  const sizes = Array.from({ length: to - from + 1 }, (_, i) => from + i);
  const w = sizes.map((N) => (shape === "even" ? 1 : 1 / N));
  const sum = w.reduce((a, b) => a + b, 0);
  return sizes.map((N, i) => ({ N, w: w[i] / sum }));
}

/** 1 : (N choose 4), up to the factor 24. */
const chance = (N: number) => 1 / (N * (N - 1) * (N - 2) * (N - 3));

/** The new weights after the largest of four tickets was m, or null if no size is possible. */
export function after(old: { N: number; w: number }[], m: number) {
  const w = old.map(({ N, w }) => (N >= m ? w * chance(N) : 0));
  const sum = w.reduce((a, b) => a + b, 0);
  return sum ? old.map(({ N }, i) => ({ N, w: w[i] / sum })) : null;
}
export const mean = (w: { N: number; w: number }[]) => w.reduce((s, x) => s + x.N * x.w, 0);
/** The weight of the confidence list for the largest ticket m. */
export const listed = (w: { N: number; w: number }[], m: number) => w.reduce((s, x) => (x.N >= m && x.N <= last(m) ? s + x.w : s), 0);
