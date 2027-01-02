// Which lists of remainders occur, and a number that has them.
import { euclid, gcd, lcm, mod } from "../ring-quotient/integers.ts";

/** The smallest number from 0 on with the remainder r modulo m and s modulo n, or null. */
export function meet(m: number, n: number, r: number, s: number): number | null {
  const [g, u] = euclid(m, n);
  return (s - r) % g ? null : mod(r + m * u * ((s - r) / g), lcm(m, n));
}
/** The numbers of the example in the text: r - s = i + j, with i a multiple of m and j a multiple of n, and |i| as small as possible. */
export function split(m: number, n: number, r: number, s: number): { i: number; j: number } | null {
  const x = meet(m, n, r, s);
  if (x === null) return null;
  const l = lcm(m, n);
  const back = r - x;
  const near = [back, back + l, back - l].sort((a, b) => Math.abs(a) - Math.abs(b) || b - a)[0];
  return { i: near, j: r - s - near };
}
/** The same for a list of moduli and remainders. */
export function meetAll(m: number[], r: number[]): number | null {
  let [x, l]: [number | null, number] = [0, 1];
  for (let k = 0; k < m.length && x !== null; k++) [x, l] = [meet(l, m[k], x, r[k]), lcm(l, m[k])];
  return x;
}
export const lcmAll = (m: number[]) => m.reduce(lcm, 1);
/** The number that is 1 modulo m[k] and 0 modulo the others, or null. Modulo 1 the remainder 1 is 0. */
export const weight = (m: number[], k: number) => meetAll(m, m.map((n, j) => (j === k ? mod(1, n) : 0)));
export const coprime = (m: number[]) => m.every((a, i) => m.every((b, j) => i >= j || gcd(a, b) === 1));

export const PRIMES = [2, 3, 5, 7, 11, 13];
/** For each k the smallest number from 0 on that has the first k remainders modulo the primes. */
export const stairs = (r: number[]) => PRIMES.map((_, k) => meetAll(PRIMES.slice(0, k + 1), r.slice(0, k + 1))!);
/** The same, but the number nearest to 0. */
export const nearest = (r: number[]) => stairs(r).map((x, k) => (2 * x > lcmAll(PRIMES.slice(0, k + 1)) ? x - lcmAll(PRIMES.slice(0, k + 1)) : x));
/** From which step on the numbers do not change any more, as an index. */
export const settled = (x: number[]) => x.findIndex((_, k) => x.slice(k).every((y) => y === x.at(-1)));
