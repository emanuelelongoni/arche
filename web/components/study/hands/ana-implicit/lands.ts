import type { P } from "./joints.ts";

/** Functions of two variables with their slopes, and a way along the zeros, so that a point can be pulled along them. */
export interface Land {
  name: string;
  f: (x: number, y: number) => number;
  slope: (x: number, y: number) => P;
  way: (s: number) => P;
  from: number;
  to: number;
  begin: number;
}
const { cos, sin, PI } = Math;
export const LANDS: Land[] = [
  { name: "the round hollow", f: (x, y) => x * x + y * y - 1, slope: (x, y) => [2 * x, 2 * y], way: (s) => [cos(s), sin(s)], from: -PI, to: PI, begin: 1.2 },
  {
    name: "the loop",
    f: (x, y) => x ** 3 + y ** 3 - 3 * x * y,
    slope: (x, y) => [3 * x * x - 3 * y, 3 * y * y - 3 * x],
    // y/x = tan s; the zeros far outside are left out.
    way: (s) => {
      const [c, d] = [cos(s), sin(s)];
      const r = (3 * c * d) / (c ** 3 + d ** 3);
      return [r * c, r * d];
    },
    from: -0.52,
    to: PI / 2 + 0.52,
    begin: 0.5,
  },
  { name: "y³ = x", f: (x, y) => y ** 3 - x, slope: (_, y) => [-1, 3 * y * y], way: (s) => [s ** 3, s], from: -1.18, to: 1.18, begin: 0.7 },
];
/** The zeros of F on the vertical line x + dx near y, found by corrections, if F rises or falls there. */
export function beside(land: Land, x: number, y: number, dx: number): number | null {
  let v = y;
  for (let i = 0; i < 60; i++) {
    const s = land.slope(x + dx, v)[1];
    if (Math.abs(s) < 1e-6) return null;
    const w = v - land.f(x + dx, v) / s;
    if (Math.abs(w - y) > 0.5) return null;
    if (Math.abs(w - v) < 1e-13) return w;
    v = w;
  }
  return null;
}
/** The real roots of t² + bt + c in rising order. */
export function roots(b: number, c: number): number[] {
  const d = b * b - 4 * c;
  if (Math.abs(d) < 1e-12) return [-b / 2];
  return d < 0 ? [] : [(-b - Math.sqrt(d)) / 2, (-b + Math.sqrt(d)) / 2];
}
export const tangent = ([p, q]: P): P => {
  const l = Math.hypot(p, q) || 1;
  return [-q / l, p / l];
};
