import { area, type P } from "./loops.ts";

/** A smooth closed shore through points at equal angles round a middle, as a polygon with many corners. */
export function shore(middle: P, far: readonly number[], n = 30): P[] {
  const k = far.length;
  const at = (i: number): P => {
    const a = (2 * Math.PI * i) / k;
    const r = far[((i % k) + k) % k];
    return [middle[0] + r * Math.cos(a), middle[1] + r * Math.sin(a)];
  };
  return far.flatMap((_, i) => {
    const [a, b, c, d] = [at(i - 1), at(i), at(i + 1), at(i + 2)];
    return Array.from({ length: n }, (_, j): P => {
      const t = j / n;
      const f = (u: 0 | 1) => (2 * b[u] + (c[u] - a[u]) * t + (2 * a[u] - 5 * b[u] + 4 * c[u] - d[u]) * t * t + (3 * b[u] - a[u] - 3 * c[u] + d[u]) * t * t * t) / 2;
      return [f(0), f(1)];
    });
  });
}

/** The elbow between a pole and a pin, to the left of the line from the pole to the pin. The arm is a, the rod is b. */
export function elbow([ox, oy]: P, [px, py]: P, a: number, b: number): P | null {
  const [dx, dy] = [px - ox, py - oy];
  const r = Math.hypot(dx, dy);
  if (r <= Math.abs(a - b) || r >= a + b) return null;
  const s = (a * a - b * b + r * r) / (2 * r);
  const t = Math.sqrt(a * a - s * s);
  return [ox + (s * dx - t * dy) / r, oy + (s * dy + t * dx) / r];
}

const angle = (o: P, p: P) => Math.atan2(p[1] - o[1], p[0] - o[0]);
/** What an angle gains from one moment to the next, without jumps. */
const gain = (from: number, to: number) => {
  const d = to - from;
  return d - 2 * Math.PI * Math.round(d / (2 * Math.PI));
};

/** The pin runs along the shore: how far a wheel at the distance c from the elbow has rolled after each step, or null if the arms do not reach every place. */
export function roll(pole: P, line: readonly P[], a: number, b: number, c: number) {
  const joints = [...line, line[0]].map((p) => elbow(pole, p, a, b));
  if (joints.some((j) => !j)) return null;
  const J = joints as P[];
  const way = [0];
  let turned = 0;
  for (let i = 0; i < line.length; i++) {
    const [p, q] = [line[i], line[(i + 1) % line.length]];
    const [from, to] = [angle(J[i], p), angle(J[i + 1], q)];
    const d = gain(from, to);
    turned += d;
    const m = from + d / 2;
    way.push(way[i] - Math.sin(m) * (J[i + 1][0] - J[i][0]) + Math.cos(m) * (J[i + 1][1] - J[i][1]) + c * d);
  }
  return { way, joints: J, round: Math.round(turned / (2 * Math.PI)) || 0 };
}
export const inside = (pole: P, line: readonly P[]) => {
  let t = 0;
  for (let i = 0; i < line.length; i++) t += gain(angle(pole, line[i]), angle(pole, line[(i + 1) % line.length]));
  return Math.abs(t) > Math.PI;
};
export { area };
