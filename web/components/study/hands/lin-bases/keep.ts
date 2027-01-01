import { QQ, columns, q, solve, type Q } from "../lin-shared/exact.ts";

export type V3 = [number, number, number];
/** For each vector of the list: null if it is kept, and otherwise how the vectors kept before it reach it. */
export function choices(list: V3[]) {
  const kept: number[] = [];
  return list.map((v, k): { i: number; c: Q }[] | null => {
    const way = kept.length ? solve(QQ, columns(kept.map((i) => list[i].map((n) => q(n))), 3), v.map((n) => q(n))).x : v.some(Boolean) ? undefined : [];
    if (!way) {
      kept.push(k);
      return null;
    }
    return way.map((c, j) => ({ i: kept[j], c }));
  });
}
