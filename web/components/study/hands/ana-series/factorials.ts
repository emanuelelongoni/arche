// n! beside its size up to one constant, and the corrections of Euler and Maclaurin for 1 + 1/2 + ... + 1/n.

/** n! / (√n (n/e)^n) */
export function quotient(n: number): number {
  let log = 0;
  for (let k = 2; k <= n; k++) log += Math.log(k);
  return Math.exp(log - (n + 0.5) * Math.log(n) + n);
}
/** The constant lies between these two numbers. */
export const between = (n: number): [number, number] => [quotient(n) * Math.exp(-1 / (8 * n)), quotient(n)];

export const GAMMA = 0.5772156649015329;
/** The Bernoulli numbers B_2, B_4, ..., B_30. */
const EVEN = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330, 854513 / 138, -236364091 / 2730, 8553103 / 6, -23749461029 / 870, 8615841276005 / 14322];
export const over = (j: number) => EVEN[j - 1] / (2 * j);
/** The number for Euler's constant from n terms and m corrections. */
export function estimate(n: number, m: number): number {
  let v = -Math.log(n) - 1 / (2 * n);
  for (let k = n; k >= 1; k--) v += 1 / k;
  for (let j = 1; j <= m; j++) v += over(j) / n ** (2 * j);
  return v;
}

/** One piece from 0 to 1: the area under the curve, and the sum in which f(0) counts c times and f(1) counts 1 - c times. */
export const PIECES: { name: string; f: (x: number) => number; area: number }[] = [
  { name: "a straight line", f: (x) => 0.3 + 0.6 * x, area: 0.6 },
  { name: "bent downwards", f: (x) => Math.sqrt(x), area: 2 / 3 },
  { name: "bent upwards", f: (x) => x * x, area: 1 / 3 },
];
export const blocks = (f: (x: number) => number, c: number) => c * f(0) + (1 - c) * f(1);
