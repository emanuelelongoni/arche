import { QQ, q, type Q } from "../lin-shared/exact.ts";

/** The rows of differences below a list of values. */
export function rows(values: number[]) {
  const out = [values];
  while (out.at(-1)!.length > 1) out.push(out.at(-1)!.slice(1).map((v, i) => v - out.at(-1)![i]));
  return out;
}
export const choose = (n: number, k: number) => {
  let c = 1;
  for (let i = 0; i < k; i++) c = (c * (n - i)) / (i + 1);
  return Math.round(c);
};
/** The value at a whole number n ≥ 0 of the polynomial c₀·C(x, 0) + c₁·C(x, 1) + … */
export const value = (c: number[], n: number) => c.reduce((s, a, k) => s + a * choose(n, k), 0);
/** The sum of its values at 0, 1, …, n − 1: every coordinate walks one place down the list. */
export const total = (c: number[], n: number) => c.reduce((s, a, k) => s + a * choose(n, k + 1), 0);
/** The coefficients of 1, x, x², x³ of c₀ + c₁·C(x, 1) + c₂·C(x, 2) + c₃·C(x, 3). */
export function powersOf(c: number[]): Q[] {
  // The rows are 1, x, x(x − 1)/2 and x(x − 1)(x − 2)/6.
  const B = [[q(1), q(0), q(0), q(0)], [q(0), q(1), q(0), q(0)], [q(0), q(-1, 2), q(1, 2), q(0)], [q(0), q(1, 3), q(-1, 2), q(1, 6)]];
  return [0, 1, 2, 3].map((j) => c.reduce((s, a, k) => QQ.add(s, QQ.mul(q(a), B[k][j])), q(0)));
}
