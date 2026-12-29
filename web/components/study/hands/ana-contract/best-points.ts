// The highest point of a path on a hill, and the nearest point of a garden to a well.
import type { Vec } from "../contours";

/** The hill: contour lines are ellipses around the summit (0, 0). */
export const hill = (x: number, y: number) => 3 - (x * x) / 4 - y * y;
/** The path y = a + bx + cx² through three points with x = -d, 0, d. */
export function through([l, m, r]: number[], d = 2.5) {
  const [a, b, c] = [m, (r - l) / (2 * d), (r + l - 2 * m) / (2 * d * d)];
  return { y: (x: number) => a + b * x + c * x * x, slope: (x: number) => b + 2 * c * x };
}
export type Path = ReturnType<typeof through>;
/** The place to which a walker on the path goes: `to`, or if the map does not show the path there, the next place that it shows, first in the direction of the walk. */
export function onMap(at: number[], to: number, from = to) {
  const q = through(at);
  const seen = (x: number) => Math.abs(x) <= 2.9 && Math.abs(q.y(x)) <= 1.95;
  const steps = Array.from({ length: 300 }, (_, i) => i / 50);
  const way = Math.sign(to - from);
  const ahead = way ? steps.map((d) => to + way * d).find(seen) : undefined;
  return ahead ?? steps.flatMap((d) => [to - d, to + d]).find(seen) ?? to;
}
export const height = (q: Path, x: number) => hill(x, q.y(x));
/** How fast one climbs, going to the right. */
export const climb = (q: Path, x: number) => -x / 2 - 2 * q.y(x) * q.slope(x);
/** With g = y - q(x), at a point where Df is a multiple of Dg = (-q', 1), the multiplier is the second partial derivative of f. */
export const multiplier = (q: Path, x: number) => -2 * q.y(x);

export type Flat = { x: number; kind: "highest" | "one of two" | "nearby" | "lowest" | "neither" };
/** All points at which the path does not cross the contour lines, from left to right. The path goes down to both sides in the end, so there is a highest one. */
export function flats(q: Path): Flat[] {
  const xs: number[] = [];
  const [from, step, n] = [-60, 0.01, 12000];
  let [x, v] = [from, climb(q, from)];
  for (let i = 1; i <= n; i++) {
    const [x1, v1] = [from + i * step, climb(q, from + i * step)];
    if (Math.abs(v1) < 1e-12) xs.push(x1);
    else if (v * v1 < 0 && Math.abs(v) >= 1e-12) {
      let [a, b] = [x, x1];
      for (let k = 0; k < 50; k++) {
        const c = (a + b) / 2;
        if (climb(q, a) * climb(q, c) <= 0) b = c;
        else a = c;
      }
      xs.push((a + b) / 2);
    }
    [x, v] = [x1, v1];
  }
  const top = Math.max(...xs.map((p) => height(q, p)));
  const tops = xs.filter((p) => top - height(q, p) < 1e-7);
  return xs.map((p) => {
    const [l, r] = [climb(q, p - 0.005), climb(q, p + 0.005)];
    const kind = tops.includes(p) ? (tops.length > 1 ? "one of two" : "highest") : l > 0 && r < 0 ? "nearby" : l < 0 && r > 0 ? "lowest" : "neither";
    return { x: p, kind };
  });
}

/** The garden x ≤ 2 + t, y ≤ 2 and a well: the nearest point, the square of its distance, and the prices of the two fences. */
export function garden([u, v]: Vec, t = 0) {
  const at: Vec = [Math.min(u, 2 + t), Math.min(v, 2)];
  return { at, least: (u - at[0]) ** 2 + (v - at[1]) ** 2, prices: [2 * (u - at[0]), 2 * (v - at[1])] as Vec, touches: [at[0] === 2 + t, at[1] === 2] };
}
