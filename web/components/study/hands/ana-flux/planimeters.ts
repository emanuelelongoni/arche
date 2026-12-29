import { area, clear, type P } from "./loops.ts";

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

/** The least and the greatest distance of the pole from the whole shore, its straight pieces included. */
export const reach = (pole: P, line: readonly P[]): [near: number, far: number] => {
  const seen = line.map(([x, y]): P => [x - pole[0], y - pole[1]]);
  return [clear(seen), Math.max(...seen.map(([x, y]) => Math.hypot(x, y)))];
};
/** Where the pin is after each corner of the shore, as a part of the whole length. */
export const parts = (line: readonly P[]) => {
  const long = [0];
  line.forEach(([x, y], i) => {
    const [u, v] = line[(i + 1) % line.length];
    long.push(long[i] + Math.hypot(u - x, v - y));
  });
  return long.map((l) => l / long[line.length]);
};

/** Each straight piece of the shore is run through in so many steps. */
const FINE = 8;
/** The pin runs along the shore: how far a wheel at the distance c from the elbow has rolled after each step, or null if the arms do not reach every place. */
export function roll(pole: P, line: readonly P[], a: number, b: number, c: number) {
  const [near, away] = reach(pole, line);
  if (near <= Math.abs(a - b) || away >= a + b) return null;
  const joints = [...line, line[0]].map((p) => elbow(pole, p, a, b));
  if (joints.some((j) => !j)) return null;
  const J = joints as P[];
  const way = [0];
  let turned = 0;
  for (let i = 0; i < line.length; i++) {
    const [p, q] = [line[i], line[(i + 1) % line.length]];
    let far = way[i];
    let [was, joint] = [p, J[i]];
    for (let k = 1; k <= FINE; k++) {
      const now: P = [p[0] + ((q[0] - p[0]) * k) / FINE, p[1] + ((q[1] - p[1]) * k) / FINE];
      const next = elbow(pole, now, a, b);
      if (!next) return null;
      const from = angle(joint, was);
      const d = gain(from, angle(next, now));
      turned += d;
      const m = from + d / 2;
      far += -Math.sin(m) * (next[0] - joint[0]) + Math.cos(m) * (next[1] - joint[1]) + c * d;
      [was, joint] = [now, next];
    }
    way.push(far);
  }
  return { way, joints: J, round: Math.round(turned / (2 * Math.PI)) || 0 };
}
export const inside = (pole: P, line: readonly P[]) => {
  let t = 0;
  for (let i = 0; i < line.length; i++) t += gain(angle(pole, line[i]), angle(pole, line[(i + 1) % line.length]));
  return Math.abs(t) > Math.PI;
};
export { area };
