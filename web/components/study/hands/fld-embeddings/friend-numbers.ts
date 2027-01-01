/** Numbers p + qy with real p, q and the agreement y² + by + c = 0. */
export type Friend = { b: number; c: number };

/** One of the two numbers with the square −1, if there are any: (2y + b)/√(4c − b²). The other is its negative. */
export function partner({ b, c }: Friend): { p: number; q: number } | null {
  const d = 4 * c - b * b;
  return d > 0 ? { p: b / Math.sqrt(d), q: 2 / Math.sqrt(d) } : null;
}
