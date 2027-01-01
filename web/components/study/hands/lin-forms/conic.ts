// The equation ax² + by² = c with remainders by an odd prime s.

export type P2 = [number, number];
export const PRIMES = [3, 5, 7, 11, 13, 17, 19];
export const mod = (n: number, s: number) => ((n % s) + s) % s;
/** Remainders written from -(s-1)/2 to (s-1)/2. */
export const near = (n: number, s: number) => (mod(n, s) > s / 2 ? mod(n, s) - s : mod(n, s));
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const squares = (s: number) => new Set(upTo(s).map((x) => (x * x) % s));
export function points(a: number, b: number, c: number, s: number): P2[] {
  return upTo(s).flatMap((x) => upTo(s).flatMap((y): P2[] => (mod(a * x * x + b * y * y - c, s) === 0 ? [[x, y]] : [])));
}
/** The point from which the lines are drawn: (-1, 0) if it lies on the curve, and otherwise the first one. */
export const start = (all: P2[], s: number) => all.find(([x, y]) => x === s - 1 && y === 0) ?? all[0];
/** The s + 1 directions: the slopes 0, …, s - 1, and at last the upright one. */
export const direction = (k: number, s: number): P2 => (k === s ? [0, 1] : [1, k]);
/** What a line through P in the direction D meets: the second point, or why there is none. */
export function meet(a: number, b: number, s: number, P: P2, D: P2): { q: number; beta: number; second: P2 | null } {
  const q = mod(a * D[0] ** 2 + b * D[1] ** 2, s);
  const beta = mod(a * P[0] * D[0] + b * P[1] * D[1], s);
  if (!q || !beta) return { q, beta, second: null };
  const t = upTo(s).find((k) => mod(2 * beta + k * q, s) === 0)!;
  return { q, beta, second: [mod(P[0] + t * D[0], s), mod(P[1] + t * D[1], s)] };
}
