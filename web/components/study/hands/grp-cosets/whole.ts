import { mod, upTo } from "./groups.ts";

// Whole numbers and their remainders.

export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const lcm = (a: number, b: number) => (a / gcd(a, b)) * b;
/** The least x ≥ 0 that leaves a modulo m and b modulo n, if there is one. */
export const solve = (m: number, n: number, a: number, b: number) => upTo(lcm(m, n)).find((x) => x % m === a && x % n === b);
export const power = (a: number, k: number, m: number) => {
  let [r, q] = [1 % m, mod(a, m)];
  for (let e = k; e > 0; e = Math.floor(e / 2)) [r, q] = [e % 2 ? (r * q) % m : r, (q * q) % m];
  return r;
};
export const units = (m: number) => upTo(m).filter((x) => gcd(x, m) === 1);
/** x, ax, a²x, … modulo m, until something comes for the second time. */
export function walk(a: number, m: number, x = 1 % m): number[] {
  const out: number[] = [];
  for (let y = mod(x, m); !out.includes(y); y = (a * y) % m) out.push(y);
  return out;
}
/** The classes with an inverse, cut into rounds under multiplication by a, which has an inverse too. */
export function rounds(a: number, m: number): number[][] {
  const out: number[][] = [];
  for (const u of units(m)) if (!out.some((r) => r.includes(u))) out.push(walk(a, m, u));
  return out;
}
/** Its least divisor greater than 1. */
export const least = (n: number) => {
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return d;
  return n;
};
/** The pack after one shuffle: the halves fall into each other, and the first card stays the first. */
export const shuffled = <T,>(pack: T[]) => pack.map((_, i) => pack[Math.floor(i / 2) + (i % 2 ? pack.length / 2 : 0)]);
