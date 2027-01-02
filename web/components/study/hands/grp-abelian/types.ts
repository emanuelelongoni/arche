/* Finite abelian groups, given by lists of orders of cyclic factors, and their diagrams of boxes. */
import { gcd } from "../numbers.ts";
import { primes, times } from "./abelian.ts";

/** Rows of boxes, the longest first, without empty rows. */
export type Shape = number[];

export const size = (orders: number[]) => orders.reduce((a, b) => a * b, 1);
/** The number of solutions of x^n = e in the product of cyclic groups of these orders. */
export const solutions = (orders: number[], n: number) => orders.reduce((a, m) => a * gcd(n, m), 1);
export const shape = (orders: number[], p: number): Shape =>
  orders
    .map((m) => times(m, p))
    .filter(Boolean)
    .sort((a, b) => b - a);
export const primesOf = (orders: number[]) => primes(size(orders)).map(([p]) => p);
/** Heights of the columns. */
export const columns = (s: Shape) => Array.from({ length: s[0] ?? 0 }, (_, k) => s.filter((r) => r > k).length);
export const boxes = (s: Shape) => s.reduce((a, b) => a + b, 0);
/** Does the shape a fit under b, row by row? */
export const fits = (a: Shape, b: Shape) => a.every((r, i) => r <= (b[i] ?? 0));

/** The invariant factors, each dividing the next. */
export function invariant(orders: number[]) {
  const ps = primesOf(orders);
  const shapes = ps.map((p) => shape(orders, p));
  const r = Math.max(0, ...shapes.map((s) => s.length));
  return Array.from({ length: r }, (_, i) => ps.reduce((d, p, j) => d * p ** (shapes[j][r - 1 - i] ?? 0), 1));
}

/** The smallest n for which x^n = e has different numbers of solutions, or null if the groups are isomorphic. */
export function difference(a: number[], b: number[]) {
  const top = Math.max(...a, ...b);
  for (let n = 1; n <= top; n++) if (solutions(a, n) !== solutions(b, n)) return n;
  return null;
}
