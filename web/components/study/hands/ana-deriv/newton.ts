// Newton's method for real polynomials, and the walk from it.

export interface Poly {
  name: string;
  f: (x: number) => number;
  df: (x: number) => number;
  zeros: number[];
  first: number;
}
const third = -1.7692923542386314;
export const POLYS: Poly[] = [
  { name: "x² − 2", f: (x) => x * x - 2, df: (x) => 2 * x, zeros: [-Math.SQRT2, Math.SQRT2], first: 0.4 },
  { name: "x³ − 2x + 2", f: (x) => x * x * x - 2 * x + 2, df: (x) => 3 * x * x - 2, zeros: [third], first: 0.1 },
  { name: "x³ − x", f: (x) => x * x * x - x, df: (x) => 3 * x * x - 1, zeros: [-1, 0, 1], first: 0.5 },
];
export type End = { kind: "zero"; zero: number; after: number } | { kind: "level"; after: number } | { kind: "wanders" };
/** The walk from x, until it is at a zero, until the slope is 0, or for 1000 steps. */
export function walk({ f, df, zeros }: Poly, x: number, most = 1000): { points: number[]; end: End } {
  const points = [x];
  for (let k = 0; k <= most; k++) {
    const zero = zeros.find((z) => Math.abs(points[k] - z) < 1e-9);
    if (zero !== undefined) return { points, end: { kind: "zero", zero, after: k } };
    if (Math.abs(df(points[k])) < 1e-12) return { points, end: { kind: "level", after: k } };
    points.push(points[k] - f(points[k]) / df(points[k]));
  }
  return { points, end: { kind: "wanders" } };
}
