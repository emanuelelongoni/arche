import { QQ, q, type Q } from "../lin-shared/exact.ts";
import { det } from "../lin-rank/minors.ts";

/** Elimination downwards, without exchanging rows. If a pivot is 0 with something else below it, `stop` is its place, and L and U are as far as they came. */
export function lu(a: number[][]): { L: Q[][]; U: Q[][]; stop?: number } {
  const U = a.map((r) => r.map((n): Q => q(n)));
  const L = a.map((_, i) => a.map((_, j): Q => q(i === j ? 1 : 0)));
  for (let k = 0; k < a.length; k++)
    for (let i = k + 1; i < a.length; i++) {
      if (!U[i][k][0]) continue;
      if (!U[k][k][0]) return { L, U, stop: k };
      const m = QQ.mul(U[i][k], QQ.inv(U[k][k]));
      L[i][k] = m;
      U[i] = U[i].map((v, j) => QQ.add(v, QQ.neg(QQ.mul(m, U[k][j]))));
    }
  return { L, U };
}
/** The determinants of the blocks in the upper left corner. */
export const minors = (a: number[][]) => a.map((_, k) => det(a.slice(0, k + 1).map((r) => r.slice(0, k + 1))));
export const ORDERS = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
