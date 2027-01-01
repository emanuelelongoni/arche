import { mod } from "../lin-shared/exact.ts";

/** Tⁿ = p·T + q for an operator with T² = aT + b. */
export function reduced(a: number, b: number, n: number): [number, number] {
  let [p, r] = [0, 1];
  for (let i = 0; i < n; i++) [p, r] = [a * p + r, b * p];
  return [p || 0, r || 0];
}
/** The product of two square tables, with remainders by p, or with whole numbers for p = 0. */
export const product = (a: number[][], b: number[][], p: number) =>
  a.map((r) =>
    b[0].map((_, j) => {
      const s = r.reduce((t, x, k) => t + x * b[k][j], 0);
      return p ? mod(s, p) : s || 0;
    }),
  );
export const minus = (a: number[][], b: number[][], p: number) => a.map((r, i) => r.map((v, j) => (p ? mod(v - b[i][j], p) : v - b[i][j])));
export const trace = (a: number[][], p: number) => {
  const s = a.reduce((t, r, i) => t + r[i], 0);
  return p ? mod(s, p) : s;
};
export const nothing = (a: number[][]) => a.every((r) => r.every((v) => !v));
/** A, A², …, k of them. */
export const upTo = (a: number[][], k: number, p: number) => Array.from({ length: k - 1 }).reduce<number[][][]>((l) => [...l, product(a, l.at(-1)!, p)], [p ? a.map((r) => r.map((v) => mod(v, p))) : a]);
/** The parts of a list with x(m+2) = 5x(m+1) − 6x(m): what stands before e and Se, and what stands before 3ᵐ and 2ᵐ. */
export const made = (x: number, y: number) => ({ e: y - 5 * x, moved: x, three: y - 2 * x, two: 3 * x - y });
export const list = (x: number, y: number, k: number) => {
  const l = [x, y];
  while (l.length < k) l.push(5 * l.at(-1)! - 6 * l.at(-2)! || 0);
  return l;
};
