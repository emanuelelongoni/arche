// The halving distance on the integers, a step x -> a + b x, and balls.

/** How often a number can be halved before it is odd. 0 can be halved for ever. */
export function halvings(n: number): number {
  if (n === 0) return Infinity;
  let v = 0;
  for (; n % 2 === 0; n /= 2) v++;
  return v;
}
/** 1/2^v, and 0 for equal numbers. */
export const halving = (m: number, n: number) => 2 ** -halvings(m - n);

export interface Step {
  a: number;
  b: number;
  from: number;
}
export const go = ({ a, b }: Step, x: number) => a + b * x || 0;
export function walk(s: Step, n: number): number[] {
  const out = [s.from];
  for (let i = 0; i < n; i++) out.push(go(s, out[i]));
  return out;
}

/** What becomes of the walk, for the usual distance and for the halving distance. */
export type Fate = "still" | "arrives" | "gap" | "never" | "away" | "to-and-fro";
export function fate(s: Step): { usual: Fate; halving: Fate; goal: [number, number] | null } {
  const { a, b, from } = s;
  /** The number that the step leaves alone, as a fraction with a positive denominator. */
  const goal: [number, number] | null = b === 1 ? null : b < 1 ? [a, 1 - b] : [-a || 0, b - 1];
  if (go(s, from) === from) return { usual: "still", halving: "still", goal: [from, 1] };
  if (b === 0) return { usual: "arrives", halving: "arrives", goal };
  const usual = b === -1 ? "to-and-fro" : "away";
  if (b % 2) return { usual, halving: "never", goal };
  return { usual, halving: goal![0] % goal![1] === 0 ? "arrives" : "gap", goal };
}

/** The ball around p with the radius 2^(1-depth) consists of the numbers that leave the same remainder as p on division by 2^depth. */
export interface Ball {
  p: number;
  depth: number;
}
export const radius = (b: Ball) => 2 ** (1 - b.depth);
export const inside = (b: Ball, x: number) => halving(b.p, x) < radius(b);
export function compare(a: Ball, b: Ball): "same" | "apart" | "a in b" | "b in a" {
  if (a.depth === b.depth) return inside(a, b.p) ? "same" : "apart";
  return a.depth > b.depth ? (inside(b, a.p) ? "a in b" : "apart") : inside(a, b.p) ? "b in a" : "apart";
}
/** The numbers from 0 to 15, sorted by their last binary digit, then by the one before it. */
export const LEAVES = Array.from({ length: 16 }, (_, i) => [8, 4, 2, 1].reduce((n, bit, k) => n + (i & bit ? 2 ** k : 0), 0));
