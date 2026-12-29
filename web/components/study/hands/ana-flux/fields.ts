/** Fields, ways and borders behind the tools on work and flux. */
export type P = [number, number];
export interface Field {
  name: string;
  at: (x: number, y: number) => P;
}
export const FIELDS: Field[] = [
  { name: "a slope", at: (x, y) => [0.4 * x + 0.6, 0.35 * y + 0.4] },
  { name: "a turning wind", at: (x, y) => [-0.4 * y, 0.4 * x] },
  { name: "a whirl round a hole", at: (x, y) => [-y / (x * x + y * y), x / (x * x + y * y)] },
];
/** The way from a to b that passes through m in the middle of its time: a parabola. */
export const through = (a: P, m: P, b: P) => (t: number): P => [0, 1].map((i) => {
  const c = 2 * m[i] - (a[i] + b[i]) / 2;
  return (1 - t) ** 2 * a[i] + 2 * t * (1 - t) * c + t * t * b[i];
}) as P;
/** The work along a way, by the values in the middle of n short steps. */
export function work(f: Field["at"], way: (t: number) => P, n = 4000) {
  let sum = 0;
  let p = way(0);
  for (let i = 1; i <= n; i++) {
    const q = way(i / n);
    const [u, v] = f((p[0] + q[0]) / 2, (p[1] + q[1]) / 2);
    sum += u * (q[0] - p[0]) + v * (q[1] - p[1]);
    p = q;
  }
  return sum;
}

/** A grid of N x N cells. Every side has a whole number, its work to the right or upwards. */
export const N = 4;
export const across = (i: number, j: number) => ((5 * i + 3 * j + i * j * j) % 7) - 3;
export const upward = (i: number, j: number) => ((2 * i + 4 * j + i * i * j) % 7) - 3;
export const turn = (i: number, j: number) => across(i, j) + upward(i + 1, j) - across(i, j + 1) - upward(i, j);
/** The sides that are not shared, in the direction that has the region on its left, each with its work. */
export function border(on: Set<number>) {
  const has = (i: number, j: number) => i >= 0 && j >= 0 && i < N && j < N && on.has(i + N * j);
  const out: { from: P; to: P; work: number }[] = [];
  for (let j = 0; j < N; j++)
    for (let i = 0; i < N; i++) {
      if (!has(i, j)) continue;
      if (!has(i, j - 1)) out.push({ from: [i, j], to: [i + 1, j], work: across(i, j) });
      if (!has(i + 1, j)) out.push({ from: [i + 1, j], to: [i + 1, j + 1], work: upward(i + 1, j) });
      if (!has(i, j + 1)) out.push({ from: [i + 1, j + 1], to: [i, j + 1], work: -across(i, j + 1) });
      if (!has(i - 1, j)) out.push({ from: [i, j + 1], to: [i, j], work: -upward(i, j) });
    }
  return out;
}

/** A polar planimeter with its pole at (0, 0): arms of the lengths A and B, the wheel at the part M of the second arm. */
export const [A, B, M] = [2.6, 2.8, 0.7];
export interface Lake {
  name: string;
  shore: (t: number) => P;
}
const ring = (c: P, r: (s: number) => number) => (t: number): P => {
  const s = 2 * Math.PI * t;
  return [c[0] + r(s) * Math.cos(s), c[1] + r(s) * Math.sin(s)];
};
export const LAKES: Lake[] = [
  { name: "a lake", shore: ring([2.6, 2.4], (s) => 0.95 + 0.22 * Math.cos(2 * s) + 0.14 * Math.sin(3 * s)) },
  { name: "a small one", shore: ring([3, 1.8], (s) => 0.6 + 0.12 * Math.cos(3 * s)) },
  { name: "a lake round the pole", shore: ring([0.2, 0], (s) => 2.6 + 0.4 * Math.cos(2 * s)) },
];
/** The elbow, for a pin at p. It is always on the same side. */
export function elbow(p: P): P {
  const d = Math.hypot(...p);
  const w = Math.atan2(p[1], p[0]) - Math.acos((A * A + d * d - B * B) / (2 * A * d));
  return [A * Math.cos(w), A * Math.sin(w)];
}
/** How far the wheel has rolled when the pin has gone from 0 to t. */
export function roll(shore: Lake["shore"], t: number, n = 3000) {
  let sum = 0;
  const wheel = (s: number) => {
    const p = shore(s);
    const e = elbow(p);
    const u: P = [(p[0] - e[0]) / B, (p[1] - e[1]) / B];
    return { u, w: [e[0] + M * u[0], e[1] + M * u[1]] as P };
  };
  let a = wheel(0);
  for (let i = 1; i <= n; i++) {
    const b = wheel((t * i) / n);
    const [ux, uy] = [(a.u[0] + b.u[0]) / 2, (a.u[1] + b.u[1]) / 2];
    sum += -uy * (b.w[0] - a.w[0]) + ux * (b.w[1] - a.w[1]);
    a = b;
  }
  return sum;
}
export function area(shore: Lake["shore"], n = 3000) {
  let sum = 0;
  for (let i = 0; i < n; i++) {
    const [[a, b], [c, d]] = [shore(i / n), shore((i + 1) / n)];
    sum += (a * d - b * c) / 2;
  }
  return sum;
}

/** The pull at the distance r (1 at the surface) in a planet with a core of the radius k that is q times as dense as the rest, compared with the pull at the surface. */
export function pull(r: number, k: number, q: number) {
  const mass = (s: number) => (s < k ? q * s ** 3 : q * k ** 3 + Math.min(s, 1) ** 3 - k ** 3);
  return r <= 0 ? 0 : mass(r) / r ** 2 / mass(1);
}

/** The two distances from a point inside the unit circle to the circle, along the direction w and against it. */
export function chord([x, y]: P, w: number): [number, number] {
  const b = x * Math.cos(w) + y * Math.sin(w);
  const root = Math.sqrt(b * b + 1 - x * x - y * y);
  return [root - b, root + b];
}

/** A smooth pulse. */
export const pulse = (x: number) => (Math.abs(x) >= 1 ? 0 : (1 - x * x) ** 3);
/** Its integral from -1 to x. */
export const gathered = (x: number) => {
  const s = Math.max(-1, Math.min(1, x));
  return s - s ** 3 + (3 * s ** 5) / 5 - s ** 7 / 7 + 16 / 35;
};
