import { cross as area, div, lowest, q, sub, zero, type Pt, type Q } from "../geo-affine/exact.ts";

/* ── A road with posts, and its photograph ────────────────────────────────────────────────── */

/** The photograph x = δs/(α + γs) of a road, from the places of the posts 1 and 2; the post 0 is at 0. */
export const photo = (one: number, two: number) => ({ alpha: 2 * (two - one), gamma: 2 * one - two, delta: one * two });
export type Photo = ReturnType<typeof photo>;
/** Where the road ends in the picture; null if it never does. */
export const horizon = (f: Photo): Q | null => (f.gamma ? q(f.delta, f.gamma) : null);
/** The number of the post that is seen at x; "end" at the horizon, null on the other side of it. */
export function post(f: Photo, x: number): Q | "end" | null {
  const d = f.delta - f.gamma * x;
  return d === 0 ? "end" : d < 0 ? null : q(f.alpha * x, d);
}
/** Where the post s is seen; null if it is not in front of the camera. */
export const seen = (f: Photo, s: number) => (f.alpha + f.gamma * s > 0 ? (f.delta * s) / (f.alpha + f.gamma * s) : null);
/** (D − B)/(C − B) and (C − A)/(D − A). If A is at infinity, the second is 1. */
export function factors(a: Q | null, b: Q, c: Q, d: Q): [Q, Q] {
  return [div(sub(d, b), sub(c, b)), a ? div(sub(c, a), sub(d, a)) : q(1)];
}

/* ── A painting in a frame, and its photograph ────────────────────────────────────────────── */

export type Four = [Pt, Pt, Pt, Pt];
/** The factors of A, B, D with −α A + β B + δ D = C, all with the height 1; null if three of the corners are on one line. */
export function factorsOf([a, b, c, d]: Four): { exact: [Q, Q, Q]; whole: number[]; whose: number } | null {
  const all = area(a, b, d);
  if (!all || !area(a, b, c) || !area(b, c, d) || !area(a, c, d)) return null;
  const exact: [Q, Q, Q] = [q(-area(c, b, d), all), q(area(a, c, d), all), q(area(a, b, c), all)];
  // the fourth is the factor of C, which is 1 here
  const w = lowest([...exact, q(1)]);
  return { exact, whole: w.slice(0, 3), whose: w[3] };
}
/** Are the heights of the four corners of one sign? Then all points of the frame have a picture. */
export const whole = (f: [Q, Q, Q]) => f.every((x) => x.n > 0n);
/** Where a point of the photograph is in the painting: the parts of the width and of the height; null if it is at infinity there. */
export function back([a, b, , d]: Four, [al, be, de]: [Q, Q, Q], x: Pt): [Q, Q] | null {
  const all = area(a, b, d);
  // the boat stands on halves
  const part = (v: number) => q(Math.round(2 * v), 2 * all);
  const [e, f, g] = [div(part(area(x, b, d)), al), div(part(area(a, x, d)), be), div(part(area(a, b, x)), de)];
  const s = [e, f, g].reduce((p, r) => q(p.n * r.d + r.n * p.d, p.d * r.d));
  return zero(s) ? null : [div(f, s), div(g, s)];
}
/** Where the point (u, v) of the painting is in the photograph. */
export function forth([a, b, , d]: Four, f: [Q, Q, Q], u: number, v: number): Pt | null {
  const [al, be, de] = f.map((x) => Number(x.n) / Number(x.d));
  const w = [(1 - u - v) * al, u * be, v * de];
  const s = w[0] + w[1] + w[2];
  return Math.abs(s) < 1e-9 ? null : ([0, 1].map((i) => (w[0] * a[i] + w[1] * b[i] + w[2] * d[i]) / s) as Pt);
}

/* ── Drawing with a ruler on a sheet that is too small ────────────────────────────────────── */

type Triple = [number, number, number];
const x3 = (a: Triple, b: Triple): Triple => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const up = (p: Pt): Triple => [p[0], p[1], 1];
export const join = (p: Pt, r: Pt): Triple => x3(up(p), up(r));
/** The common point of two lines; null if there is none, or not exactly one. */
export function meet(l: Triple, m: Triple): Pt | null {
  const [x, y, z] = x3(l, m);
  const n = Math.hypot(l[0], l[1]) * Math.hypot(m[0], m[1]);
  return !n || Math.abs(z) < 1e-9 * n ? null : [x / z, y / z];
}
export const off = (l: Triple, p: Pt) => Math.abs(l[0] * p[0] + l[1] * p[1] + l[2]) / Math.hypot(l[0], l[1]);
/**
 * The point off the paper. l and m by two points each, X the point; b and c go from X to the points B on l and C on m;
 * a joins B and C, a′ joins two other points B2 on l and C2 on m; o goes through a ∩ a′ and the point O on b.
 */
export function beyond(l: [Pt, Pt], m: [Pt, Pt], X: Pt, B: Pt, C: Pt, B2: Pt, C2: Pt, O: Pt) {
  const S = meet(join(B, C), join(B2, C2));
  if (!S) return null;
  const o = join(S, O);
  const T = meet(o, join(X, C));
  if (!T) return { S };
  const Y = meet(join(O, B2), join(T, C2));
  if (!Y) return { S, T };
  return { S, T, Y, goal: meet(join(l[0], l[1]), join(m[0], m[1])) };
}

