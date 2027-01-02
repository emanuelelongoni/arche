import { QQ, kernel, q, rank, type Q } from "../lin-shared/exact.ts";

export type V3 = [number, number, number];
/** A subspace of the space of all (x, y, z), by the equations that it satisfies and by vectors that span it. */
type Flat = { eqs: Q[][]; span: Q[][] };
const flat = (v: V3, planes: boolean): Flat => {
  const row = [v.map((n) => q(n))];
  const rest = kernel(QQ, row, 3);
  return planes ? { eqs: row, span: rest } : { eqs: rest, span: row };
};
const dimSpan = (f: Flat[]) => {
  const all = f.flatMap((o) => o.span);
  return all.length ? rank(QQ, all) : 0;
};
const dimMeet = (f: Flat[]) => {
  const all = f.flatMap((o) => o.eqs);
  return 3 - (all.length ? rank(QQ, all) : 0);
};
/** The dimensions of three lines through (0, 0, 0) with given directions, or of three planes with given normal vectors, and of all their intersections and their sum. */
export function sizes(vs: V3[], planes: boolean) {
  const f = vs.map((v) => flat(v, planes));
  const one = f.map((o) => dimSpan([o]));
  const two = [[0, 1], [0, 2], [1, 2]].map(([a, b]) => dimMeet([f[a], f[b]]));
  const three = dimMeet(f);
  const plus = (l: number[]) => l.reduce((a, b) => a + b, 0);
  return { one, two, three, sum: dimSpan(f), rule: plus(one) - plus(two) + three };
}
