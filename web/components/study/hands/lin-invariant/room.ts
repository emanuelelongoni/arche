import { QQ, q, rank, times } from "../lin-shared/exact.ts";
import { exact } from "../lin-shared/poly.ts";

/** For a triangular matrix: each eigenvalue, how often it stands on the diagonal, and the dimension of its eigenspace. */
export const count = (a: number[][]) =>
  [...new Set(a.map((r, i) => r[i]))].map((l) => ({ l, m: a.filter((r, i) => r[i] === l).length, d: a.length - rank(QQ, less(a, l)) }));
export const less = (a: number[][], l: number) => exact(a.map((r, i) => r.map((v, j) => (i === j ? v - l : v))));
/** The product of the factors T − λ, each of them once. */
export const once = (a: number[][]) => count(a).map(({ l }) => less(a, l)).reduce((x, y) => times(QQ, x, y), a.map((_, i) => a.map((_, j) => q(i === j ? 1 : 0))));
