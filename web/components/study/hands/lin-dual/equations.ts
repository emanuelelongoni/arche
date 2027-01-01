import { QQ, columns, kernel, q, rank, solve, type Q } from "../lin-shared/exact.ts";
import { inWholes } from "../lin-bases/names.ts";

export type V3 = [number, number, number];
const row = (v: V3) => v.map((n) => q(n));
/** Equations ax + by + cz = 0 that hold for all these vectors, and of which all others are combinations. */
export const equations = (vs: V3[]): V3[] => (vs.length ? (kernel(QQ, vs.map(row)).map(inWholes) as V3[]) : [[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
export const dim = (vs: V3[]) => (vs.length ? rank(QQ, vs.map(row)) : 0);
/** v as a combination of the others, or numbers whose product with each of the others is 0 and with v is 1. */
export function stranger(vs: V3[], v: V3): { by: Q[]; witness?: undefined } | { by?: undefined; witness: Q[] } {
  if (!vs.length) {
    const k = v.findIndex(Boolean);
    return k < 0 ? { by: [] } : { witness: v.map((n, i) => (i === k ? q(1, n) : q(0))) };
  }
  const { x, witness } = solve(QQ, columns(vs.map(row), 3), row(v));
  return x ? { by: x } : { witness };
}
