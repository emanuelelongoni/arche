/** The values of the matrix with the rows (a, b) and (0, d) on complex unit vectors, as the shadow of a sphere. b ≥ 0 is real. */
import type { V3 } from "./forms.ts";

export type C = [number, number];
export type Tri = { a: C; d: C; b: number };

/** The point of the sphere that belongs to the unit vector (v1, v2). */
export const point = (v1: C, v2: C): V3 => [2 * (v1[0] * v2[0] + v1[1] * v2[1]), 2 * (v1[0] * v2[1] - v1[1] * v2[0]), v1[0] ** 2 + v1[1] ** 2 - v2[0] ** 2 - v2[1] ** 2];
/** A unit vector that belongs to a point of the sphere, with a first coordinate that is real and not negative. */
export function vector([x, y, z]: V3): [C, C] {
  const r = Math.sqrt(Math.max(0, (1 + z) / 2));
  return r < 1e-6 ? [[0, 0], [1, 0]] : [[r, 0], [x / 2 / r, y / 2 / r]];
}
/** The value that belongs to a point of space. */
export const shadow = ({ a, d, b }: Tri, [x, y, z]: V3): C => [(a[0] + d[0] + z * (a[0] - d[0]) + b * x) / 2, (a[1] + d[1] + z * (a[1] - d[1]) + b * y) / 2];
/** The points of the border of the shadow, one for each direction of the plane. */
export function border(m: Tri, steps = 72): C[] {
  const h: C = [(m.a[0] - m.d[0]) / 2, (m.a[1] - m.d[1]) / 2];
  return Array.from({ length: steps }, (_, i) => {
    const [c, s] = [Math.cos((2 * Math.PI * i) / steps), Math.sin((2 * Math.PI * i) / steps)];
    const g: V3 = [(m.b / 2) * c, (m.b / 2) * s, h[0] * c + h[1] * s];
    const l = Math.hypot(...g);
    return shadow(m, l < 1e-12 ? [0, 0, 0] : (g.map((t) => t / l) as V3));
  });
}
/** The half-axes of the shadow, the longer one first, and its largest real part. */
export const size = ({ a, d, b }: Tri) => ({ long: Math.hypot(a[0] - d[0], a[1] - d[1], b) / 2, short: b / 2, right: (a[0] + d[0] + Math.hypot(a[0] - d[0], b)) / 2 });
