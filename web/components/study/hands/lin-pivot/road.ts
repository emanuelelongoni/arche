import { QQ, q, reduce, type Q } from "../lin-shared/exact.ts";

export type M = Q[][];
export const times = (a: M, i: number, c: Q): M => a.map((r, k) => (k === i ? r.map((v) => QQ.mul(c, v)) : r));
/** Row `to` becomes itself plus c times row `from`. */
export const plus = (a: M, from: number, to: number, c: Q): M => a.map((r, k) => (k === to ? r.map((v, j) => QQ.add(v, QQ.mul(c, a[from][j]))) : r));
export const exchange = (a: M): M => [a[1], a[0]];
export const end = (a: M) => reduce(QQ, a);
export const same = (a: M, b: M) => a.join(";") === b.join(";");
/** Numbers that are still pleasant to look at. */
export const small = (a: M) => a.flat().every(([n, d]) => Math.abs(n) < 10000 && d < 1000);
export const exact = (rows: number[][]): M => rows.map((r) => r.map((n) => q(n)));
