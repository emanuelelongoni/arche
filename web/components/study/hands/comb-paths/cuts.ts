// A polygon with the corners 0, …, n. The side from 0 to n lies at the bottom, and the side from i to i + 1 carries the i-th of n letters.
// A way to cut it into triangles is the list of its diagonals [i, j] with i < j.
import { upTo } from "../grp-permutations/perm.ts";

export type Cut = number[][];
const has = (c: Cut, n: number, i: number, j: number) => j - i === 1 || (i === 0 && j === n) || c.some(([a, b]) => a === i && b === j);
const tidy = (c: Cut) => c.map(([a, b]) => [Math.min(a, b), Math.max(a, b)]).sort((x, y) => x[0] - y[0] || x[1] - y[1]);
/** The third corner of the triangle over i, j on the side of the letters between them. */
export const over = (c: Cut, n: number, i: number, j: number) => upTo(j - i - 1).map((k) => i + 1 + k).find((k) => has(c, n, i, k) && has(c, n, k, j))!;
export function product(c: Cut, n: number, i = 0, j = n): string {
  if (j - i === 1) return "abcdefgh"[i];
  const k = over(c, n, i, j);
  const part = (a: number, b: number) => (b - a === 1 ? product(c, n, a, b) : `(${product(c, n, a, b)})`);
  return part(i, k) + part(k, j);
}
/** All triangles, the last multiplication first. */
export function triangles(c: Cut, n: number, i = 0, j = n): number[][] {
  if (j - i < 2) return [];
  const k = over(c, n, i, j);
  return [[i, k, j], ...triangles(c, n, i, k), ...triangles(c, n, k, j)];
}
/** Take a diagonal away, and put the other one of the same quadrilateral in its place. */
export function flipped(c: Cut, n: number, d: number[]): Cut {
  const ends = triangles(c, n).filter((t) => t.includes(d[0]) && t.includes(d[1])).map((t) => t.find((x) => !d.includes(x))!);
  return tidy([...c.filter((e) => e.join() !== d.join()), ends]);
}
/** The polygon turned by one step. */
export const turned = (c: Cut, n: number): Cut => tidy(c.map(([a, b]) => [(a + 1) % (n + 1), (b + 1) % (n + 1)]));
export const same = (c: Cut, d: Cut) => tidy(c).join(" ") === tidy(d).join(" ");
/** After how many steps does the cut look the same again? */
export function period(c: Cut, n: number) {
  let [k, d] = [1, turned(c, n)];
  while (!same(c, d)) [k, d] = [k + 1, turned(d, n)];
  return k;
}
/** One letter after another, from the left. */
export const fan = (n: number): Cut => upTo(Math.max(0, n - 2)).map((i) => [0, i + 2]);

export const catalan = (n: number): number => (n ? (catalan(n - 1) * 2 * (2 * n - 1)) / (n + 1) : 1);

/** Brackets as steps 1 and −1: the length of the shortest beginning whose sum is s, or 0. */
export function ahead(b: number[], s: number) {
  let sum = 0;
  for (let i = 0; i < b.length; i++) if ((sum += b[i]) === s) return i + 1;
  return 0;
}
export const reflected = (b: number[], t: number) => b.map((x, i) => (i < t ? -x : x));
export const sign = (b: number[]) => b.map((x) => (x > 0 ? "(" : ")")).join("");
