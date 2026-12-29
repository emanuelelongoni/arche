// Dice, powers and polynomials on a clock, for the tools on polynomial rings.
import { gcd, mod, upTo, valueAt } from "../ring-quotient/integers.ts";

/** In how many cases each sum occurs, as the entry at that sum. */
export function sums(one: number[], two: number[]): number[] {
  const out: number[] = Array(Math.max(...one) + Math.max(...two) + 1).fill(0);
  for (const a of one) for (const b of two) out[a + b]++;
  return out;
}
export type Taken = { sum: number; cases: number; face: number; left: number[] };
/** The faces of a die, found from the sums with an ordinary one: the largest sum first. */
export function recover(told: number[]): Taken[] {
  const steps: Taken[] = [];
  let left = told;
  while (left.some((c) => c)) {
    const sum = left.findLastIndex((c) => c > 0);
    const cases = left[sum];
    left = left.map((c, k) => (k > sum - 6 && k <= sum ? c - cases : c));
    steps.push({ sum, cases, face: sum - 6, left });
  }
  return steps;
}

/** The coefficients [a, b] with s^k = as + b, for k = 1, …, n with n ≥ 1, if s² = us + v. */
export function powers(u: number, v: number, n: number): [number, number][] {
  const out: [number, number][] = [[1, 0]];
  while (out.length < n) {
    const [a, b] = out.at(-1)!;
    out.push([u * a + b, v * a]);
  }
  return out;
}

/** A polynomial with the values h at 0, …, n - 1 modulo n, the constant coefficient first, or null if there is none. */
export function through(h: number[]): number[] | null {
  const n = h.length;
  let [p, product]: [number[], number[]] = [[0], [1]];
  for (let k = 0; k < n; k++) {
    const [step, miss] = [valueAt(product, k, n), mod(h[k] - valueAt(p, k, n), n)];
    const c = upTo(n).find((x) => mod(x * step, n) === miss);
    if (c === undefined) return null;
    p = product.map((a, i) => mod((p[i] ?? 0) + c * a, n));
    product = [0, ...product].map((a, i) => mod(a - k * (product[i] ?? 0), n));
  }
  while (p.length > 1 && !p.at(-1)) p.pop();
  return p;
}
/**
 * Two hours a and b that are equal modulo a divisor g of n, but whose values are not. Then no polynomial has the values.
 * For n up to 7 there are such hours whenever no polynomial has the values. For n = 8 this is false: take 4 at 4, and 0 elsewhere.
 */
export function conflict(h: number[]): { a: number; b: number; g: number } | null {
  const n = h.length;
  for (let b = 1; b < n; b++)
    for (let a = 0; a < b; a++) {
      const g = gcd(b - a, n);
      if ((h[a] - h[b]) % g) return { a, b, g };
    }
  return null;
}

/** The value of an integer polynomial, the constant coefficient first. */
export const at = (c: number[], x: number) => c.reduceRight((v, k) => v * x + k, 0);
export const digits = (v: number, base: number): number[] => (v < base ? [v] : [v % base, ...digits(Math.floor(v / base), base)]);

/** For each hour t on the clock with eleven hours: how many pairs b, c give t + bX + cX² the known values at the known places. */
export const fitting = (known: [number, number][]) =>
  upTo(11).map((t) => upTo(121).filter((k) => known.every(([x, y]) => valueAt([t, k % 11, Math.floor(k / 11)], x, 11) === y)).length);

export type Two = [number, number, number, number];
export const times = ([a, b, c, d]: Two, [e, f, g, h]: Two): Two => [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h];
export const plus = (x: Two, y: Two, k = 1) => x.map((a, i) => a + k * y[i]) as Two;
export const same = (x: number[], y: number[]) => x.every((a, i) => a === y[i]);
