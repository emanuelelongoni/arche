import { QQ, q, solve, type Q } from "../lin-shared/exact.ts";

/** The coefficients of 1, x, x², … of the polynomial of degree less than k through k values at 0, 1, …, k − 1. */
export const through = (values: number[]): Q[] =>
  solve(
    QQ,
    values.map((_, x) => values.map((_, j) => q(x ** j))),
    values.map((v) => q(v)),
  ).x!;
export const at = (c: Q[], x: number) => c.reduceRight((s, [n, d]) => s * x + n / d, 0);
/** x(x − 1)⋯(x − k + 1), which is 0 at the first k places. */
export const nothing = (k: number, x: number) => Array.from({ length: k }, (_, i) => x - i).reduce((a, b) => a * b, 1);
/** The value at 5 of the polynomial of degree at most 4 through five values. */
export const forced = (values: number[]) => Math.round(at(through(values.slice(0, 5)), 5));
