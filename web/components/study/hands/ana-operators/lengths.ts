// The mathematics of the tools on operators: three instruments, lists, a way of straight pieces, two laws in turn.
import { ONE, add, apply, exp, mul, times, type Four, type Pair } from "../ana-plane/two.ts";

export interface Curve {
  name: string;
  f: (x: number) => number;
  /** Its height at 1, its area and its slope at 1. */
  shows: [number, number, number];
}
export const CURVES: Curve[] = [
  { name: "a hill", f: (x) => 3 * x * (1 - x), shows: [0, 0.5, -3] },
  { name: "a climb", f: (x) => 0.2 + 0.5 * x * x, shows: [0.7, 0.2 + 0.5 / 3, 1] },
  { name: "a level one", f: () => 0.5, shows: [0.5, 0.5, 0] },
];
/** What the three instruments show for c xⁿ/n: height, area, slope. And its two lengths: the largest height, and the area. */
export const added = (c: number, n: number) => ({ shows: [c / n, c / (n * (n + 1)), c] as const, lengths: [Math.abs(c) / n, Math.abs(c) / (n * (n + 1))] as const });

export interface List {
  name: string;
  at: (n: number) => number;
  /** The least upper bound of the sizes after the first N. */
  after: (N: number) => number;
  /** The length of the class. */
  left: number;
  says: string;
}
const swing = (n: number) => (n % 2 ? -1 : 1);
const START = [2.4, -1.9, 0.3, 2.1, -2.6, 1.5, 2.2, -0.4];
export const LISTS: List[] = [
  { name: "a wild beginning", at: (n) => START[n - 1] ?? swing(n) * (n % 3 ? 1 - 1 / n : 0.3), after: (N) => Math.max(1, ...START.slice(N).map(Math.abs)), left: 1, says: "No late entry has the size 1, but they come back as close to it as you like." },
  { name: "1, ½, ⅓, …", at: (n) => 1 / n, after: (N) => 1 / (N + 1), left: 0, says: "It fades away, so its class counts as zero. But whatever N is, something is left. No finite list does it at one stroke." },
  { name: "towards −0.8", at: (n) => -0.8 + 3 / n, after: (N) => Math.max(0.8, N < 3 ? Math.abs(-0.8 + 3 / (N + 1)) : 0), left: 0.8, says: "It converges to −0.8. This number is all that is left of it, and the length is its size." },
];

/** The corners of the way p, p + tAp, p + tAp + (tA)²p/2, … until the pieces are too short to be seen. */
export function pieces(A: Four, t: number, p: Pair): Pair[] {
  const out: Pair[] = [p];
  let piece = p;
  for (let k = 1; k <= 60; k++) {
    const [x, y] = apply(A, piece);
    piece = [(x * t) / k, (y * t) / k];
    if (piece[0] === 0 && piece[1] === 0) break;
    const [u, v] = out.at(-1)!;
    out.push([u + piece[0], v + piece[1]]);
    if (k > t * Math.hypot(...A) && Math.hypot(...piece) < 1e-4) break;
  }
  return out;
}

/** n turns: each time first the law B and then the law A, each for the n-th part of the time. */
export const inTurn = (A: Four, B: Four, n: number): Four => {
  const once = mul(exp(times(1 / n, A)), exp(times(1 / n, B)));
  return Array.from({ length: n }).reduce<Four>((m) => mul(once, m), ONE);
};
export const together = (A: Four, B: Four) => exp(add(A, B));
/** The places on that way, with `fine` places for each part of a turn. */
export function turns(A: Four, B: Four, n: number, p: Pair, fine: number): Pair[][] {
  const out: Pair[][] = [];
  let at = p;
  for (let i = 0; i < n; i++)
    for (const law of [B, A]) {
      const part = Array.from({ length: fine + 1 }, (_, k) => apply(exp(times(k / fine / n, law)), at));
      out.push(part);
      at = part.at(-1)!;
    }
  return out;
}
