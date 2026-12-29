// A closed line through a few points, and how often it goes around another point.
import { around } from "../top-simplicial/net.ts";
export type Point = [number, number];

const PARTS = 24;
/** The line as many short straight pieces: a smooth curve through the points, one after the other, and back to the first. */
export const curve = (through: readonly Point[]): Point[] =>
  through.flatMap((p1, i) => {
    const n = through.length;
    const [p0, p2, p3] = [through[(i + n - 1) % n], through[(i + 1) % n], through[(i + 2) % n]];
    return Array.from({ length: PARTS }, (_, k) => {
      const t = k / PARTS;
      const at = (j: 0 | 1) => Math.round(50 * (2 * p1[j] + (p2[j] - p0[j]) * t + (2 * p0[j] - 5 * p1[j] + 4 * p2[j] - p3[j]) * t * t + (3 * p1[j] - p0[j] - 3 * p2[j] + p3[j]) * t * t * t)) / 100;
      return [at(0), at(1)] as Point;
    });
  });
/** Against the clock on a picture, where down is plus. */
export const turns = (line: readonly Point[], hole: Point) => -around(line, hole) || 0;
/** The distance from a point to the line. */
export const distance = (line: readonly Point[], [x, y]: Point) =>
  Math.min(
    ...line.map(([px, py], i) => {
      const [qx, qy] = line[(i + 1) % line.length];
      const l = (qx - px) ** 2 + (qy - py) ** 2;
      const t = l ? Math.min(1, Math.max(0, ((x - px) * (qx - px) + (y - py) * (qy - py)) / l)) : 0;
      return Math.hypot(px + t * (qx - px) - x, py + t * (qy - py) - y);
    }),
  );
