// A book that spins freely, without gravity and air: Euler's equations, followed in small steps. No drawing here.
// tests/unit/lab-book.test.ts compares the steps with the exact solution, energy and angular momentum.

type Vec = number[];
/** The long, the middle and the short side, in centimetres. */
export const SIDES = [24, 16, 3];
export const AXES = ["long", "middle", "short"] as const;
/** Moments of inertia about the long, the middle and the short axis. The mass is 12, so that the usual 1/12 drops out. */
export const INERTIA = [SIDES[1] ** 2 + SIDES[2] ** 2, SIDES[0] ** 2 + SIDES[2] ** 2, SIDES[0] ** 2 + SIDES[1] ** 2];
/** One turn a second. */
export const SPIN = 2 * Math.PI;
/** How far the spin starts off its axis, in degrees. */
export const NUDGES = [3, 1, 0.3, 0.1, 0.01];
/** A thousand times smaller than the smallest of them. */
export const UNSEEN = 1e-5;
export const STEP = 1 / 2000;

const cross = (a: Vec, b: Vec) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a: Vec, b: Vec) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];

/** The angular momentum as seen from the book (three numbers), then the attitude of the book (a unit quaternion w, x, y, z). */
export type State = number[];
export const omega = (s: State): Vec => INERTIA.map((i, k) => s[k] / i);
export const attitude = (s: State): Vec => s.slice(3);
export const energy = (s: State) => dot(s, omega(s)) / 2;
export const momentum = (s: State) => Math.hypot(s[0], s[1], s[2]);

function rate(s: State): State {
  const w = omega(s);
  const q = attitude(s);
  return [
    ...cross(s, w),
    -(q[1] * w[0] + q[2] * w[1] + q[3] * w[2]) / 2,
    (q[0] * w[0] + q[2] * w[2] - q[3] * w[1]) / 2,
    (q[0] * w[1] - q[1] * w[2] + q[3] * w[0]) / 2,
    (q[0] * w[2] + q[1] * w[1] - q[2] * w[0]) / 2,
  ];
}
/** One step of the time h, by the method of Runge and Kutta of the fourth order. */
export function step(s: State, h = STEP): State {
  const by = (b: State, k: number) => s.map((x, i) => x + k * b[i]);
  const a = rate(s);
  const b = rate(by(a, h / 2));
  const c = rate(by(b, h / 2));
  const d = rate(by(c, h));
  const next = s.map((x, i) => x + (h / 6) * (a[i] + 2 * b[i] + 2 * c[i] + d[i]));
  const n = Math.hypot(next[3], next[4], next[5], next[6]);
  return next.map((x, i) => (i < 3 ? x : x / n));
}
/** A direction that is fixed in the book, as it lies in the room. */
export function turn(q: Vec, v: Vec): Vec {
  const u = q.slice(1);
  const t = cross(u, v).map((x) => 2 * x);
  const c = cross(u, t);
  return v.map((x, i) => x + q[0] * t[i] + c[i]);
}
/** The shortest rotation that carries the unit vector a to the unit vector b. */
function carry(a: Vec, b: Vec): Vec {
  const q = [1 + dot(a, b), ...cross(a, b)];
  const n = Math.hypot(...q);
  return n < 1e-9 ? [0, 0, 0, 1] : q.map((x) => x / n);
}
/** The axis towards which the spin is tilted at the beginning, for each axis. */
const TOWARDS = [2, 2, 1];
/** One turn a second about an axis that lies `degrees` beside the given one. The angular momentum points upwards in the room. */
export function letGo(axis: number, degrees: number): State {
  const e = (degrees * Math.PI) / 180;
  const w = [0, 0, 0];
  w[axis] = SPIN * Math.cos(e);
  w[TOWARDS[axis]] = SPIN * Math.sin(e);
  const l = w.map((x, i) => x * INERTIA[i]);
  const size = Math.hypot(...l);
  return [...l, ...carry(l.map((x) => x / size), [0, 1, 0])];
}

/** While the tilt x away from the middle axis is small, x″ = λ²x. This is λ, per second. */
export const GROWTH = SPIN * Math.sqrt(((INERTIA[1] - INERTIA[0]) * (INERTIA[2] - INERTIA[1])) / (INERTIA[0] * INERTIA[2]));
/** How much longer the book waits, nearly, if the nudge is ten times smaller. */
export const PER_TEN = (2 * Math.LN10) / GROWTH;

/** The time between two turnovers about the middle axis, from the solution by elliptic functions and the arithmetic-geometric mean. */
export function exactWait(degrees: number): number {
  const s = letGo(1, degrees);
  const m2 = momentum(s) ** 2;
  const e2 = 2 * energy(s);
  const [a, b, c] = INERTIA;
  const near = (c - b) * (m2 - e2 * a);
  const far = (b - a) * (e2 * c - m2);
  const speed = Math.sqrt(Math.max(near, far) / (a * b * c));
  let x = 1;
  // near - far, written so that nothing cancels when the nudge is tiny.
  const apart = (c - a) * (s[2] ** 2 * (1 - b / c) + s[0] ** 2 * (1 - b / a));
  let y = Math.sqrt(Math.abs(apart) / Math.max(near, far));
  for (let i = 0; i < 40; i++) [x, y] = [(x + y) / 2, Math.sqrt(x * y)];
  return Math.PI / x / speed;
}

/** One waiting time: the nudge in degrees, the seconds, and whether the reader crossed it out. */
export interface Reading {
  nudge: number;
  wait: number;
  struck?: boolean;
}
/** On semi-logarithmic paper: 0 for a nudge of 1°, and one more for each factor of ten. */
export const across = (nudge: number) => -Math.log10(nudge);
/** The line that fits best, wait = at + per · across(nudge). Asks for two different nudges. */
export function fit(readings: Reading[]): { at: number; per: number } | null {
  const ps = readings.filter((r) => !r.struck).map((r) => [across(r.nudge), r.wait]);
  const mx = ps.reduce((t, p) => t + p[0], 0) / ps.length;
  const my = ps.reduce((t, p) => t + p[1], 0) / ps.length;
  const sxx = ps.reduce((t, p) => t + (p[0] - mx) ** 2, 0);
  if (!(sxx > 0)) return null;
  const per = ps.reduce((t, p) => t + (p[0] - mx) * (p[1] - my), 0) / sxx;
  return { per, at: my - per * mx };
}
/** With how many nudges the reader has measured, without what is crossed out. */
export const kinds = (readings: Reading[]) => new Set(readings.filter((r) => !r.struck).map((r) => r.nudge)).size;
