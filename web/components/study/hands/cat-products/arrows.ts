// Remainders that name a number, and products where an arrow means "divides": what the two tools compute.

export interface Asked {
  n: number;
  a: number;
  b: number;
}
export const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
/** The numbers below n that leave these two remainders. */
export const who = ({ n, a, b }: Asked, i: number, j: number) => upTo(n).filter((k) => k % a === i && k % b === j);

export const divides = (a: number, b: number) => b % a === 0;
export const from1 = (n: number) => upTo(n).map((i) => i + 1);
export const isProduct = (x: number, y: number, p: number) => divides(p, x) && divides(p, y) && from1(Math.min(x, y)).every((s) => !divides(s, x) || !divides(s, y) || divides(s, p));
