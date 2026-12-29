// The door y″ + 2cy′ + y = 0, the swing y″ + y = cos ωt, laws u′ = Au of the plane, and a law that is only nearly linear.
import { apply, det, exp, times, trace, type Four, type Pair } from "../ana-plane/two.ts";

export const DOOR = (c: number): Four => [0, 1, -1, -2 * c];
/** The angle at the time t ≥ 0, from the roots, so that no number becomes too large on the way. For c > 0. */
export function doorAt(c: number, [y, v]: Pair, t: number) {
  const w = Math.sqrt(Math.abs(c * c - 1));
  if (c === 1) return Math.exp(-t) * (y + (v + y) * t);
  if (c < 1) return Math.exp(-c * t) * (y * Math.cos(w * t) + ((v + c * y) / w) * Math.sin(w * t));
  // The slower root is −1/(c + w), the other one −(c + w).
  const [p, q] = [-1 / (c + w), -(c + w)];
  return ((v - q * y) * Math.exp(p * t) - (v - p * y) * Math.exp(q * t)) / (p - q);
}
/** The times t ≥ 0 at which the door turns round, in order: at most one for c ≥ 1, and those up to `until` for c < 1. */
function turns(c: number, [y, v]: Pair, until: number) {
  const w = Math.sqrt(Math.abs(c * c - 1));
  if (c < 1) {
    // The speed is e^(−ct) times v·cos wt − (y + cv)/w · sin wt.
    const first = ((Math.atan2(v * w, y + c * v) % Math.PI) + Math.PI) % Math.PI;
    return Array.from({ length: Math.max(0, Math.floor((until * w - first) / Math.PI) + 1) }, (_, j) => (first + j * Math.PI) / w);
  }
  const t = c === 1 ? v / (v + y) : Math.log(((v - slow(c) * y) * fast(c)) / ((v - fast(c) * y) * slow(c))) / (slow(c) - fast(c));
  return t >= 0 && Number.isFinite(t) ? [t] : [];
}
const slow = (c: number) => -1 / (c + Math.sqrt(c * c - 1));
const fast = (c: number) => -(c + Math.sqrt(c * c - 1));
/** How fast the slowest solution of the door dies out: like e to the power of −rt. */
export const slowest = (c: number) => (c <= 1 ? c : 1 / (c + Math.sqrt(c * c - 1)));
/** The time after which the door stays within `tiny` of shut. It lies after the last turning point that is further away, and before the next one. */
export function shutAfter(c: number, start: Pair, tiny: number) {
  const far = (t: number) => Math.abs(doorAt(c, start, t)) > tiny;
  // From here on every solution with such a start is small enough: its size is at most (|y| + max(1, c)|y| + |v|)(1 + t) e^(−rt).
  let end = 1;
  while (((1 + Math.max(1, c)) * Math.abs(start[0]) + Math.abs(start[1])) * (1 + end) * Math.exp(-slowest(c) * end) > tiny || (1 + end) * slowest(c) < 1) end *= 2;
  const at = [0, ...turns(c, start, end), end];
  const i = at.findLastIndex(far);
  if (i < 0) return 0;
  let [from, to] = [at[i], at[i + 1] ?? end];
  for (let k = 0; k < 60; k++) {
    const mid = (from + to) / 2;
    if (far(mid)) from = mid;
    else to = mid;
  }
  return to;
}
/** The swing at rest that is pushed with cos ωt. */
export const pushed = (w: number, t: number) => (Math.abs(w - 1) < 1e-9 ? (t / 2) * Math.sin(t) : (2 / (1 - w * w)) * Math.sin(((1 + w) * t) / 2) * Math.sin(((1 - w) * t) / 2));

export type Kind = { kind: "two"; l: number; m: number } | { kind: "scalar"; l: number } | { kind: "late"; l: number } | { kind: "turn"; a: number; b: number };
/** The eigenvalues of A, l ≥ m, or a ± ib with b > 0. `late` is one eigenvalue with one line of eigenvectors only. */
export function kinds(A: Four): Kind {
  const h = trace(A) / 2;
  const q = h * h - det(A);
  if (Math.abs(q) < 1e-9) return A[1] === 0 && A[2] === 0 ? { kind: "scalar", l: h } : { kind: "late", l: h };
  return q > 0 ? { kind: "two", l: h + Math.sqrt(q), m: h - Math.sqrt(q) } : { kind: "turn", a: h, b: Math.sqrt(-q) };
}
/** Does A take v to a multiple of v? */
export const kept = (A: Four, v: Pair) => {
  const w = apply(A, v);
  return Math.abs(v[0] * w[1] - v[1] * w[0]) < 1e-9;
};

/** The machine x′ = −x + cy, y′ = −gy. */
export const MACHINE = (c: number, g: number): Four => [-1, c, 0, -g];
/** All squares of the length that are still to come, as px² + 2qxy + ry². For g > 0. */
export function future(c: number, g: number) {
  const q = c / (2 * (1 + g));
  return { p: 0.5, q, r: (1 + 2 * c * q) / (2 * g) };
}
export const ruler = ({ p, q, r }: { p: number; q: number; r: number }, [x, y]: Pair) => p * x * x + 2 * q * x * y + r * y * y;

/** The largest length on the solution of the machine for 0 ≤ t ≤ 10: the best of many moments, then looked at closely. */
export function longest(c: number, g: number, start: Pair) {
  const at = (t: number) => Math.hypot(...apply(exp(times(t, MACHINE(c, g))), start));
  let [best, step] = [0, 0.025];
  for (let i = 1; i <= 400; i++) if (at(i * step) > at(best)) best = i * step;
  for (; step > 1e-7; step /= 2) for (const t of [best - step, best + step]) if (t >= 0 && t <= 10 && at(t) > at(best)) best = t;
  return at(best);
}

/** The law x′ = −x + cy + x², y′ = −gy, in small steps, until x passes `far` or the time is over. */
export function nearly(c: number, g: number, start: Pair, { time = 16, far = 6, dt = 0.01 } = {}) {
  const f = ([x, y]: Pair): Pair => [-x + c * y + x * x, -g * y];
  const go = ([x, y]: Pair, [u, v]: Pair, s: number): Pair => [x + s * u, y + s * v];
  const path: Pair[] = [start];
  let z = start;
  for (let t = 0; dt > 0 ? t < time : t > -time; t += dt) {
    const k1 = f(z);
    const k2 = f(go(z, k1, dt / 2));
    const k3 = f(go(z, k2, dt / 2));
    const k4 = f(go(z, k3, dt));
    z = [z[0] + (dt / 6) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]), z[1] + (dt / 6) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])];
    path.push(z);
    if (Math.abs(z[0]) > far || Math.abs(z[1]) > far) return { path, escapes: true };
  }
  return { path, escapes: false };
}
/** The starts that come to rest at (1, 0) divide those that come to 0 from those that run away. Followed back in time. For g > 0. */
export function border(c: number, g: number): Pair[] {
  const l = Math.hypot(c, 1 + g);
  return [1, -1].flatMap((s) => {
    const { path } = nearly(c, g, [1 - (s * 1e-3 * c) / l, (s * 1e-3 * (1 + g)) / l], { dt: -0.01, time: 40, far: 4 });
    return s === 1 ? path.reverse() : path;
  });
}
