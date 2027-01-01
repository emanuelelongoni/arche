import { QQ, columns, q, reduce, times, type Q } from "../lin-shared/exact.ts";
import type { P2 } from "./names.ts";

export type M = Q[][];
const m = (a: number, b: number, c: number, d: number, by = 1): M => [[q(a, by), q(b, by)], [q(c, by), q(d, by)]];
/** Maps of the plane by their tables in the standard basis, and what each becomes when it is done twice. */
export const MAPS: { name: string; A: M; twice: string; easy?: string }[] = [
  { name: "the mirror", A: m(-3, 4, 4, 3, 5), twice: "Whoever reflects twice is back at the beginning. So in every basis the square is the identity matrix." },
  { name: "a shadow", A: m(1, 1, 1, 1, 2), twice: "A shadow of the shadow is the shadow. So in every basis the square is the table itself." },
  { name: "(x, y) ↦ (y, 0)", A: m(0, 1, 0, 0), twice: "Done twice, this map sends everything to 0. So in every basis the square is 0." },
  { name: "a quarter turn", A: m(0, -1, 1, 0), twice: "Two quarter turns send every vector to its negative. So in every basis the square is −1 times the identity matrix." },
];
/** The table of the map A in the basis b, or null if b is no basis. */
export function tableIn(A: M, b: [P2, P2]): M | null {
  const P = columns(b.map((v) => v.map((n) => q(n))), 2);
  const { E, pivots } = reduce(QQ, P);
  return pivots.length < 2 ? null : times(QQ, E, times(QQ, A, P));
}
export const image = (A: M, v: P2): P2 => A.map((r) => r.reduce((s, [n, d], i) => s + (n / d) * v[i], 0)) as P2;
export const square = (A: M) => times(QQ, A, A);
export const diagonal = (A: M) => !A[0][1][0] && !A[1][0][0];
