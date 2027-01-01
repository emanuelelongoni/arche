import type { View } from "../geo-helly/field";
import { gcd } from "../numbers.ts";
import { add, by, conj, dot, far, len, mul, over, sub, type P } from "../geo-triangle/plane.ts";

/** A circle or line with a side, as the vector (k, x, y, m) of k|z|² − 2(x, y)·z + m = 0 with x² + y² − km = 1. */
export type V = readonly [number, number, number, number];

export const circle = (c: P, r: number): V => [1 / r, c[0] / r, c[1] / r, (dot(c, c) - r * r) / r];
/** The line u·z = h with |u| = 1. */
export const line = (u: P, h: number): V => [0, u[0], u[1], 2 * h];
export const prod = (v: V, w: V) => v[1] * w[1] + v[2] * w[2] - (v[0] * w[3] + v[3] * w[0]) / 2;
export const plus = (v: V, w: V, t = 1): V => [v[0] + t * w[0], v[1] + t * w[1], v[2] + t * w[2], v[3] + t * w[3]];
export const times = (t: number, v: V): V => [t * v[0], t * v[1], t * v[2], t * v[3]];
export const straight = (v: V) => Math.abs(v[0]) < 1e-4;
export const centre = (v: V): P => [v[1] / v[0], v[2] / v[0]];
export const radius = (v: V) => 1 / Math.abs(v[0]);
/** The inversion in n, applied to v. */
export const turnIn = (n: V, v: V): V => plus(v, n, -2 * prod(v, n));
/** The inversion of a point in the circle with the centre c and the radius r. */
export const sent = (p: P, c: P, r: number): P => { const d = sub(p, c); return add(c, by((r * r) / dot(d, d), d)); };

/** The circle or line in the drawing. */
export function trace(v: View, k: V) {
  if (straight(k)) return v.line([k[1], k[2]], k[3] / 2).replace(/-?\d+\.\d+/g, (x) => String(Math.round(Number(x))));
  const [c, r] = [centre(k), radius(k)];
  const n = (x: number) => Math.round(x * 100) / 100;
  const [x, y, s] = [v.x(c), v.y(c), n(r * v.s)];
  return `M${n(x - s)} ${y}a${s} ${s} 0 1 0 ${n(2 * s)} 0a${s} ${s} 0 1 0 ${n(-2 * s)} 0Z`;
}

/** A vector perpendicular to three others, with the length 1. */
export function perpendicular(a: V, b: V, c: V): V {
  const low = (v: V) => [-v[3] / 2, v[1], v[2], -v[0] / 2];
  const m = [a, b, c].map(low);
  const det3 = (i: number, j: number, k: number) => m[0][i] * (m[1][j] * m[2][k] - m[1][k] * m[2][j]) - m[0][j] * (m[1][i] * m[2][k] - m[1][k] * m[2][i]) + m[0][k] * (m[1][i] * m[2][j] - m[1][j] * m[2][i]);
  const d: V = [det3(1, 2, 3), -det3(0, 2, 3), det3(0, 1, 3), -det3(0, 1, 2)];
  return times(1 / Math.sqrt(prod(d, d)), d);
}

/** The two points that are mirror images in the ring |z| = R and in the coin with the centre d > 0 and the radius r. */
export function common(R: number, r: number, d: number): [number, number] {
  const s = (R * R + d * d - r * r) / d;
  const z = 2 * R * R / (s + Math.sqrt(s * s - 4 * R * R));
  return [z, (R * R) / z];
}

/** n beads between the ring and the coin, the first in the direction `start` (in degrees) after the inversion that gives one centre. */
export function beads(R: number, r: number, d: number, n: number, start = 180): { list: V[]; half: number } {
  const g = (R * R + r * r - d * d) / (2 * R * r);
  const half = Math.asin(Math.sqrt((g - 1) / (g + 1)));
  const at = (c: number, A: number, B: number, j: number) => {
    const a = (start * Math.PI) / 180 + 2 * half * j;
    return circle([c + ((A + B) / 2) * Math.cos(a), ((A + B) / 2) * Math.sin(a)], Math.abs(A - B) / 2);
  };
  if (d < 1e-9) return { list: Array.from({ length: n }, (_, j) => at(0, R, r, j)), half };
  const [, far2] = common(R, r, d);
  const mirror = circle([far2, 0], R);
  const [a, b] = [turnIn(mirror, circle([0, 0], R)), turnIn(mirror, circle([d, 0], r))];
  return { list: Array.from({ length: n }, (_, j) => turnIn(mirror, at(centre(a)[0], radius(a), radius(b), j))), half };
}

/** Points of the plane with infinity, as null. */
export type Z = P | null;
export type Matrix = readonly [P, P, P, P];
export function moved([a, b, c, d]: Matrix, z: Z): Z {
  if (!z) return len(c) < 1e-12 ? null : over(a, c);
  const low = add(mul(c, z), d);
  return len(low) < 1e-9 ? null : over(add(mul(a, z), b), low);
}
/** The point of the sphere with the shadow z. */
export function lifted(z: Z): readonly [number, number, number] {
  if (!z) return [0, 0, 1];
  const q = 1 + dot(z, z);
  return [(2 * z[0]) / q, (2 * z[1]) / q, (q - 2) / q];
}
export const shadow = ([x, y, t]: readonly [number, number, number]): Z => (1 - t < 1e-9 ? null : [x / (1 - t), y / (1 - t)]);

/** The steps of the packing that begins with four circles that touch each other. */
export function packing(first: readonly [V, V, V, V], steps: number, least: number): V[] {
  const all: V[] = [...first];
  let front: { q: V[]; last: number }[] = [{ q: [...first], last: -1 }];
  for (let s = 0; s < steps; s++) {
    const next: typeof front = [];
    for (const { q, last } of front)
      for (let i = 0; i < 4; i++) {
        if (i === last) continue;
        const others = q.filter((_, j) => j !== i);
        const u = plus(times(2, plus(plus(others[0], others[1]), others[2])), q[i], -1);
        if (u[0] > 1 / least) continue;
        all.push(u);
        next.push({ q: q.map((x, j) => (j === i ? u : x)), last: i });
      }
    front = next;
  }
  return all;
}

/** All circles that touch three circles, for the signs e (1 from outside, −1 from inside) and their opposites. A negative radius belongs to the opposite signs. */
export function touching(cs: readonly [P, P, P], rs: readonly number[], e: readonly number[]): { x: P; rho: number }[] {
  const [a, b, c] = cs;
  const row = (q: P, i: number) => ({ u: by(2, sub(a, q)), h: rs[i] ** 2 - rs[0] ** 2 - dot(q, q) + dot(a, a), t: 2 * (e[i] * rs[i] - e[0] * rs[0]) });
  const [A, B] = [row(b, 1), row(c, 2)];
  // u·x = t rho − ... : from |x−q|² − |x−a|² = (rho + e r)² − (rho + e0 r0)²
  const D = A.u[0] * B.u[1] - A.u[1] * B.u[0];
  const solve = (p: number, q: number): P => [(p * B.u[1] - q * A.u[1]) / D, (A.u[0] * q - B.u[0] * p) / D];
  const [p, q] = [solve(A.t, B.t), solve(A.h, B.h)];
  const w = sub(q, a);
  const [k2, k1, k0] = [dot(p, p) - 1, 2 * dot(p, w) - 2 * e[0] * rs[0], dot(w, w) - rs[0] ** 2];
  const at = (rho: number) => ({ x: add(by(rho, p), q), rho });
  if (Math.abs(k2) < 1e-12) return Math.abs(k1) < 1e-12 ? [] : [at(-k0 / k1)];
  const disc = k1 * k1 - 4 * k2 * k0;
  if (disc < -1e-9) return [];
  const s = Math.sqrt(Math.max(0, disc));
  return [at((-k1 + s) / (2 * k2)), at((-k1 - s) / (2 * k2))];
}

/** Six balls around three balls that touch each other: curvatures, and the ring in the plane of its centres. */
export function ringOfSix(a: number, b: number, c: number, turn: number) {
  const [A, B] = [[0, 0] as P, [a + b, 0] as P];
  const x = ((a + c) ** 2 - (b + c) ** 2 + (a + b) ** 2) / (2 * (a + b));
  const C: P = [x, Math.sqrt((a + c) ** 2 - x * x)];
  const v = [circle(A, a), circle(B, b), circle(C, c)] as const;
  const n = plus(plus(v[0], v[1]), v[2]);
  let e = perpendicular(...v);
  if (e[0] < 0) e = times(-1, e);
  const S = n[0];
  const rows = Array.from({ length: 6 }, (_, j) => {
    const t = ((turn + 60 * j) * Math.PI) / 180;
    const u = plus(n, e, 2 * Math.cos(t));
    return { k: u[0], w: [u[1], u[2], 2 * Math.sin(t)] as const, t };
  });
  return { S, amplitude: 2 * e[0], rows, three: [{ c: A, r: a }, { c: B, r: b }, { c: C, r: c }], n, e };
}
/** A fraction, with ∞ as 1/0. */
export type Pair = readonly [number, number];
const low = ([p, q]: Pair): Pair => { const g = gcd(p, q) || 1; const s = q < 0 || (q === 0 && p < 0) ? -1 : 1; return [(s * p) / g, (s * q) / g]; };
/** The first numbers of a map with whole entries, used again and again. */
export function way(m: readonly number[], first: Pair, n: number): Pair[] {
  const out = [low(first)];
  while (out.length <= n) { const [p, q] = out[out.length - 1]; out.push(low([m[0] * p + m[1] * q, m[2] * p + m[3] * q])); }
  return out;
}

const FAR: P[] = [[0, 0], [4, 0], [0, 4]];
const T = (() => { const c: P = [1.35, 1.35]; const s = 2 / Math.sqrt(3); return [225, 345, 105].map((d): P => add(c, by(s, [Math.cos((d * Math.PI) / 180), Math.sin((d * Math.PI) / 180)]))); })();
/** Three coins of radius 1, pushed together. */
export const coins = (t: number) => FAR.map((p, i) => add(by(1 - t, p), by(t, T[i]))) as unknown as readonly [P, P, P];


export { add, by, conj, dot, far, len, mul, over, sub };
export type { P };
