// The polynomial through some points, by the matrix of powers.
import { QQ, q, solve, type Q } from "../lin-shared/exact.ts";
import type { P2 } from "./areas.ts";

/** The coefficients of the polynomial of degree less than the number of points, or null if two points stand above each other. */
export function through(points: P2[]): Q[] | null {
  if (new Set(points.map((p) => p[0])).size < points.length) return null;
  if (!points.length) return [];
  return solve(QQ, points.map(([x]) => points.map((_, j) => q(x ** j))), points.map((p) => q(p[1]))).x!;
}
/** The factors x_j - x_i for i < j, in the order of the pairs (1, 2), (1, 3), (2, 3), … */
export const differences = (points: P2[]) => points.flatMap(([x], j) => points.slice(0, j).map((p) => x - p[0]));
export const value = (c: Q[], x: number) => c.reduceRight((s, [n, d]) => s * x + n / d, 0);
