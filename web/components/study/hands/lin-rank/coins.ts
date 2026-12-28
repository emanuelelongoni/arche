import { FF, rank } from "../lin-shared/exact.ts";

/** Tables of zeros and ones, where 1 + 1 = 0. */
export type Bits = number[][];
export const turned = (a: Bits): Bits => a[0].map((_, j) => a.map((r) => r[j]));
/** Row `to` becomes itself plus row `from`. */
export const add = (a: Bits, from: number, to: number): Bits => a.map((r, i) => (i === to ? r.map((v, j) => (v + a[from][j]) % 2) : r));
export const swap = (a: Bits, i: number, k: number): Bits => a.map((_, l) => a[l === i ? k : l === k ? i : l]);
export const rankOf = (a: Bits) => rank(FF(2), a);
/** How many n by n tables have the rank r. Choose r rows of the reduced table and the columns one after the other. */
export function many(n: number, r: number) {
  let [up, down] = [1, 1];
  for (let i = 0; i < r; i++) [up, down] = [up * (2 ** n - 2 ** i) ** 2, down * (2 ** r - 2 ** i)];
  return up / down;
}
