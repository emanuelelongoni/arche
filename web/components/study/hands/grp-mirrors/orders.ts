/** Three mirrors with prescribed orders p, q, r: a triangle on the sphere, in the plane or in the hyperbolic plane. */
export type P = [number, number];
export type Mirror = { n: P } | { c: P; r: number };

export const sum = (p: number, q: number, r: number) => q * r + p * r + p * q - p * q * r; // sign of 1/p + 1/q + 1/r - 1
export const total = (p: number, q: number, r: number) => (sum(p, q, r) > 0 ? (4 * p * q * r) / sum(p, q, r) : Infinity);

/** Walls one and two meet in the middle of the paper at the angle 180/p. The third meets them at 180/q and 180/r. */
export function three(p: number, q: number, r: number): Mirror[] {
  const A = Math.PI / p;
  const [cq, cr] = [Math.cos(Math.PI / q), Math.cos(Math.PI / r)];
  // u.(0,1) = cq and u.(sin A, -cos A) = cr
  const u: P = [(cr + cq * Math.cos(A)) / Math.sin(A), cq];
  const one: Mirror = { n: [0, 1] };
  const two: Mirror = { n: [Math.sin(A), -Math.cos(A)] };
  const s = sum(p, q, r);
  if (s === 0) return [one, two, { c: [u[0] * 1e6, u[1] * 1e6], r: 1e6 - 1 }];
  const size = 1 / Math.sqrt(Math.abs(u[0] ** 2 + u[1] ** 2 - 1));
  const k = s < 0 ? size : -size;
  return [one, two, { c: [k * u[0], k * u[1]], r: size }];
}
export const reflect = (m: Mirror, [x, y]: P): P => {
  if ("n" in m) {
    const d = 2 * (x * m.n[0] + y * m.n[1]);
    return [x - d * m.n[0], y - d * m.n[1]];
  }
  const [a, b] = [x - m.c[0], y - m.c[1]];
  const f = (m.r * m.r) / (a * a + b * b);
  return [m.c[0] + f * a, m.c[1] + f * b];
};
/** Where the ray from the middle in the direction d meets the third mirror. */
function corner(m: { c: P; r: number }, d: P): P {
  const b = d[0] * m.c[0] + d[1] * m.c[1];
  const e = m.c[0] ** 2 + m.c[1] ** 2 - m.r ** 2;
  const w = Math.sqrt(Math.max(0, b * b - e));
  // The product of the two roots is e, so this form does not lose digits when the mirror is almost straight.
  const t = e > 0 ? e / (b + w) : b + w;
  return [t * d[0], t * d[1]];
}
export interface Tile { word: number[]; edge: P[]; middle: P }
/** The first room and its images, by the number of walls between. */
export function tiles(p: number, q: number, r: number, most: number): Tile[] {
  const w = three(p, q, r);
  const third = w[2] as { c: P; r: number };
  const A = Math.PI / p;
  const [b, c] = [corner(third, [1, 0]), corner(third, [Math.cos(A), Math.sin(A)])];
  const n = 14;
  const mix = (u: P, v: P, t: number): P => [u[0] + t * (v[0] - u[0]), u[1] + t * (v[1] - u[1])];
  const arc = Array.from({ length: n + 1 }, (_, i) => {
    const m = mix(b, c, i / n);
    const l = Math.hypot(...m);
    return corner(third, [m[0] / l, m[1] / l]);
  });
  const edge: P[] = [...Array.from({ length: n }, (_, i) => mix([0, 0], b, i / n)), ...arc, ...Array.from({ length: n - 1 }, (_, i) => mix(c, [0, 0], (i + 1) / n))];
  const middle = edge.reduce<P>((s, e) => [s[0] + e[0] / edge.length, s[1] + e[1] / edge.length], [0, 0]);
  const key = ([x, y]: P) => {
    const s = 1 + x * x + y * y;
    return `${Math.round((4e4 * x) / s)},${Math.round((4e4 * y) / s)},${Math.round((4e4 * (x * x + y * y)) / s)}`;
  };
  const out: Tile[] = [{ word: [], edge, middle }];
  const seen = new Set([key(middle)]);
  for (let i = 0; i < out.length && out.length < most; i++)
    for (let k = 0; k < 3; k++) {
      // the word k w is the image of the room w in wall k
      const m = reflect(w[k], out[i].middle);
      if (seen.has(key(m))) continue;
      seen.add(key(m));
      out.push({ word: [k, ...out[i].word], middle: m, edge: out[i].edge.map((e) => reflect(w[k], e)) });
    }
  return out;
}
