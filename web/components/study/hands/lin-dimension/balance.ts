import { QQ, kernel, q, reduce, type Q } from "../lin-shared/exact.ts";
import { inWholes } from "../lin-bases/names.ts";

/** A basis of the three-dimensional space in two parts: `lost` is a basis of the kernel, and `kept` are the standard vectors that complete it, with their images. */
export function balance(rows: number[][]) {
  const A: Q[][] = rows.map((r) => r.map((n) => q(n)));
  const { pivots } = reduce(QQ, A);
  return {
    lost: kernel(QQ, A, 3).map(inWholes),
    kept: pivots.map((j) => ({ v: [0, 1, 2].map((i) => (i === j ? 1 : 0)), to: rows.map((r) => r[j]) })),
  };
}
