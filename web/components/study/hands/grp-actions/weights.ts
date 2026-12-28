// Points of the plane with weights, and what somebody with an origin of their own makes of them.
export type Point = [number, number];

/** O + λ₁(P₁ − O) + … */
export const total = (o: Point, ps: Point[], w: number[]): Point => [0, 1].map((i) => o[i] + ps.reduce((s, p, j) => s + w[j] * (p[i] - o[i]), 0)) as Point;
/** The numbers a, b, c with p = aA + bB + cC and the sum 1; nothing if the three points lie on one line. */
export function triple(p: Point, [A, B, C]: Point[]): [number, number, number] | null {
  const cross = (u: Point, v: Point, w: Point) => (v[0] - u[0]) * (w[1] - u[1]) - (v[1] - u[1]) * (w[0] - u[0]);
  const all = cross(A, B, C);
  if (Math.abs(all) < 1) return null;
  const [a, b] = [cross(p, B, C) / all, cross(A, p, C) / all];
  return [a, b, 1 - a - b];
}
/** The three numbers with two decimals, so that they still add up to 1: the largest one takes what rounding left over. */
export function shown(t: number[]): number[] {
  const cents = t.map((x) => Math.round(100 * x));
  const largest = cents.reduce((b, x, i) => (Math.abs(x) > Math.abs(cents[b]) ? i : b), 0);
  cents[largest] += 100 - cents.reduce((a, b) => a + b, 0);
  return cents.map((x) => x / 100);
}
