import { QQ, q, solve, type Q } from "../lin-shared/exact.ts";

/** Places are given in twelfths. The different ones among them, from left to right. */
export const places = (t: number[]) => [...new Set(t)].sort((a, b) => a - b);
/** Weights with which the heights at these places give the area between 0 and 1 for every polynomial of degree at most 2, or null. */
export const weights = (t: number[]): Q[] | null =>
  solve(
    QQ,
    [0, 1, 2].map((k) => t.map((n) => q(n ** k, 12 ** k))),
    [0, 1, 2].map((k) => q(1, k + 1)),
  ).x ?? null;
/** The parabola through heights at three different places, or through fewer the line or the constant: its coefficients. */
export const curve = (t: number[], h: number[]): Q[] =>
  solve(
    QQ,
    t.map((n) => t.map((_, k) => q(n ** k, 12 ** k))),
    h.map((v) => q(v)),
  ).x!;
export const area = (c: Q[]) => c.reduce((s, a, k) => QQ.add(s, QQ.mul(a, q(1, k + 1))), q(0));
/** The area of the parabola (x − a)(x − b), which has the height 0 at both places. If there is only one, it counts twice. */
export const hidden = ([a, b = a]: number[]): Q => area([q(a * b, 144), q(-a - b, 12), q(1)]);
