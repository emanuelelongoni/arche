// Matrices of size three with the entries 0 and 1, calculated modulo 2.
import { FF, solve, times } from "../lin-shared/exact.ts";

export type M = number[][];
const F = FF(2);
const ONE: M = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
/** v, Tv, T²v and T³v. */
export const path = (T: M, v: number[]) => [0, 1, 2].reduce((l, i) => [...l, times(F, T, l[i].map((x) => [x])).map((r) => r[0])], [v]);
/** The coefficients c₀, c₁, …, 1 of the smallest polynomial that makes the first member of a list 0. */
function smallest(l: number[][]) {
  for (let d = 0; ; d++) {
    if (l[d].every((x) => !x)) return [...Array<number>(d).fill(0), 1];
    const { x } = d ? solve(F, l[d].map((_, i) => l.slice(0, d).map((w) => w[i])), l[d]) : { x: undefined };
    if (x) return [...x, 1];
  }
}
export const own = (T: M, v: number[]) => smallest(path(T, v));
export const minimal = (T: M) => {
  const p = [ONE];
  for (let i = 0; i < 3; i++) p.push(times(F, T, p[i]));
  return smallest(p.map((m) => m.flat()));
};
/** The polynomials that name T: each divides the next. */
export function name(T: M): number[][] {
  const m = minimal(T);
  if (m.length === 4) return [m];
  if (m.length === 2) return [m, m, m];
  return [[(T[0][0] + T[1][1] + T[2][2] + m[1]) % 2, 1], m];
}
const ALL = Array.from({ length: 8 }, (_, i) => [i >> 2, (i >> 1) & 1, i & 1]);
const inside = (T: M, W: number[][]) => W.every((w) => W.some((x) => x.join() === path(T, w)[1].join()));
/** A subspace that T keeps and that fills the space together with the span of v, Tv, …, or null. */
export function complement(T: M, v: number[]): number[][] | null {
  const d = own(T, v).length - 1;
  const p = path(T, v).slice(0, d);
  const U = ALL.filter((x) => (d ? !!solve(F, x.map((_, i) => p.map((w) => w[i])), x).x : x.every((c) => !c)));
  const lines = ALL.slice(1).map((x) => [ALL[0], x]);
  const planes = ALL.slice(1).map((f) => ALL.filter((x) => x.reduce((s, c, i) => s + c * f[i], 0) % 2 === 0));
  const spaces = [[[ALL[0]]], lines, planes, [ALL]][3 - d];
  return spaces.find((W) => inside(T, W) && W.filter((w) => U.some((u) => u.join() === w.join())).length === 1) ?? null;
}
/** The six lists of the invertible matrices. */
export const SIX = [
  [[1, 1, 0, 1]],
  [[1, 0, 1, 1]],
  [[1, 0, 0, 1]],
  [[1, 1, 1, 1]],
  [[1, 1], [1, 0, 1]],
  [[1, 1], [1, 1], [1, 1]],
];
let counted: Map<string, number> | null = null;
/** How many of the 512 matrices have the same name. */
export function many(names: number[][]) {
  if (!counted) {
    counted = new Map();
    for (let n = 0; n < 512; n++) {
      const key = JSON.stringify(name([0, 3, 6].map((r) => [0, 1, 2].map((c) => (n >> (r + c)) & 1))));
      counted.set(key, (counted.get(key) ?? 0) + 1);
    }
  }
  return counted.get(JSON.stringify(names)) ?? 0;
}
