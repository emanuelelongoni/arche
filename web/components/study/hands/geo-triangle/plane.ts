/** Triangles in the plane, computed from the definitions. A point is a pair, and also a complex number. */
export type P = readonly [number, number];
export type T = readonly [P, P, P];

export const add = (...ps: P[]): P => [ps.reduce((s, p) => s + p[0], 0), ps.reduce((s, p) => s + p[1], 0)];
export const by = (k: number, p: P): P => [k * p[0], k * p[1]];
export const sub = (p: P, q: P): P => [p[0] - q[0], p[1] - q[1]];
export const dot = (p: P, q: P) => p[0] * q[0] + p[1] * q[1];
export const det = (p: P, q: P) => p[0] * q[1] - p[1] * q[0];
export const len = (p: P) => Math.hypot(p[0], p[1]);
export const far = (p: P, q: P) => len(sub(p, q));
export const mul = (p: P, q: P): P => [p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]];
export const mid = (p: P, q: P): P => by(0.5, add(p, q));
export const unit = (degrees: number): P => [Math.cos((degrees * Math.PI) / 180), Math.sin((degrees * Math.PI) / 180)];
export const W = unit(120);
export const V = unit(240);

/** The point p after the turn by so many degrees, against the clock, about c. */
export const turned = (p: P, c: P, degrees: number): P => add(c, mul(unit(degrees), sub(p, c)));
export const area = ([a, b, c]: T) => det(sub(b, a), sub(c, a)) / 2;
export const centroid = (t: T): P => by(1 / 3, add(...t));
/** The sides opposite to the three corners. */
export const sides = ([a, b, c]: T) => [far(b, c), far(c, a), far(a, b)] as const;
export const flat = (t: T) => Math.abs(area(t)) < 1e-9;

export function circumcentre([a, b, c]: T): P {
  const [u, v] = [sub(b, a), sub(c, a)];
  const d = 2 * det(u, v);
  return add(a, [(v[1] * dot(u, u) - u[1] * dot(v, v)) / d, (u[0] * dot(v, v) - v[0] * dot(u, u)) / d]);
}
export const orthocentre = (t: T): P => add(...t, by(-2, circumcentre(t)));
export function incentre(t: T): P {
  const s = sides(t);
  return by(1 / (s[0] + s[1] + s[2]), add(by(s[0], t[0]), by(s[1], t[1]), by(s[2], t[2])));
}
/** The foot of the perpendicular from p to the line through a and b. */
export function foot(p: P, a: P, b: P): P {
  const u = sub(b, a);
  return add(a, by(dot(sub(p, a), u) / dot(u, u), u));
}

/** The numbers g, Q, P with a = g + Q + P, b = g + wQ + w²P, c = g + w²Q + wP. */
export const parts = ([a, b, c]: T) => ({
  g: centroid([a, b, c]),
  Q: by(1 / 3, add(a, mul(V, b), mul(W, c))),
  P: by(1 / 3, add(a, mul(W, b), mul(V, c))),
});

/** The common point of the bisector at a and the perpendicular in the middle of bc, and its feet on ab and ac. Null if |ab| = |ac|. */
export function falseProof([a, b, c]: T) {
  const [r, s] = [far(a, b), far(a, c)];
  if (Math.abs(r - s) < 1e-9 || flat([a, b, c])) return null;
  const u = add(by(1 / r, sub(b, a)), by(1 / s, sub(c, a)));
  const n = sub(c, b);
  const K = add(a, by(dot(sub(mid(b, c), a), n) / dot(u, n), u));
  return { K, E: foot(K, a, b), F: foot(K, a, c) };
}

/** The best place for one well: the point that sees the corners under equal angles, or the corner with an angle of at least 120°. */
export function well(t: T): { at: P; corner: number } {
  for (let i = 0; i < 3; i++) {
    const [u, v] = [sub(t[(i + 1) % 3], t[i]), sub(t[(i + 2) % 3], t[i])];
    if (dot(u, v) <= -0.5 * len(u) * len(v) + 1e-9) return { at: t[i], corner: i };
  }
  // The lines from the corners to the tips of the equilateral triangles outside on the opposite sides meet there.
  const o: T = area(t) > 0 ? t : [t[0], t[2], t[1]];
  const tip = (p: P, q: P) => turned(q, p, -60);
  const [d, e] = [sub(tip(o[1], o[2]), o[0]), sub(tip(o[2], o[0]), o[1])];
  const k = det(sub(o[1], o[0]), e) / det(d, e);
  return { at: add(o[0], by(k, d)), corner: -1 };
}
export const roads = (t: T, p: P) => t.reduce((s, q) => s + far(p, q), 0);

const turnBy = (radians: number): P => [Math.cos(radians), Math.sin(radians)];
export const conj = (p: P): P => [p[0], -p[1]];
export const over = (p: P, q: P): P => by(1 / dot(q, q), mul(p, conj(q)));

/** The point of the sphere of shapes: its shadow and its height. Null for three equal points. */
export function shape(t: T): { shadow: P; height: number } | null {
  const { Q, P: R } = parts(t);
  const n = dot(Q, Q) + dot(R, R);
  return n < 1e-12 ? null : { shadow: by(2 / n, mul(Q, conj(R))), height: (dot(Q, Q) - dot(R, R)) / n };
}
/** The second end of the chord from p that touches the coin (centre c, radius r) and has it on its left. The circle goes through p and has the centre 0. */
export function tangentChord(p: P, c: P, r: number): P {
  const u = sub(c, p);
  const d = mul(turnBy(-Math.asin(r / len(u))), by(1 / len(u), u));
  return add(p, by(-2 * dot(p, d), d));
}
/** The point -(uv + vw + wu), when the corner a at the angle 90° + t has walked on by t and its root u has gone along. */
export function walked(t: number, beta = 200, gamma = 320) {
  const u = unit((90 + t) / 2);
  const v = by(-1, unit(beta / 2));
  const w = unit(gamma / 2);
  const j = by(-1, add(mul(u, v), mul(v, w), mul(w, u)));
  return { corners: [unit(90 + t), unit(beta), unit(gamma)] as T, j };
}
/** One round: the tips w with z' - w = ζ^k (z - w). */
export function round(z: readonly P[], k: number): P[] {
  const n = z.length;
  const q = unit((360 * k) / n);
  return z.map((p, j) => over(sub(z[(j + 1) % n], mul(q, p)), sub([1, 0], q)));
}
/** The factors of the n regular parts. */
export const factors = (z: readonly P[]): P[] => z.map((_, l) => by(1 / z.length, add(...z.map((p, j) => mul(p, unit((-360 * l * j) / z.length))))));

/** The common points of the rays that divide the angles into thirds: beside ab, bc and ca. */
export function thirds(t: T): T {
  const ray = (p: P, q: P, r: P): P => {
    const [x, y] = [sub(q, p), sub(r, p)];
    return mul(turnBy(Math.atan2(det(x, y), dot(x, y)) / 3), x);
  };
  const meet = (a: P, u: P, b: P, v: P) => add(a, by(det(sub(b, a), v) / det(u, v), u));
  const side = (i: number) => {
    const [p, q, r] = [t[i], t[(i + 1) % 3], t[(i + 2) % 3]];
    return meet(p, ray(p, q, r), q, ray(q, p, r));
  };
  return [side(0), side(1), side(2)];
}
