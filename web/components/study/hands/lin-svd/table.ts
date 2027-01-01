// Singular values of small tables, the two factors of a plane map, and random questions.
import type { Map2, Vec } from "./plane.ts";
import { products } from "./plane.ts";

/** A = Σ s u vᵀ, ordered by size, for a real table with at least as many rows as columns. One turns pairs of columns until all are perpendicular. */
export function terms(A: number[][]): { s: number; u: number[]; v: number[] }[] {
  const n = A[0].length;
  const cols = Array.from({ length: n }, (_, j) => A.map((r) => r[j]));
  const V = Array.from({ length: n }, (_, j) => Array.from({ length: n }, (_, i) => (i === j ? 1 : 0)));
  const dot = (x: number[], y: number[]) => x.reduce((t, a, i) => t + a * y[i], 0);
  for (let round = 0, off = 1; round < 40 && off > 1e-13; round++) {
    off = 0;
    for (let i = 0; i < n; i++)
      for (let j = i + 1; j < n; j++) {
        const [p, q, r] = [dot(cols[i], cols[i]), dot(cols[i], cols[j]), dot(cols[j], cols[j])];
        if (Math.abs(q) < 1e-15 * Math.sqrt(p * r) || Math.abs(q) < 1e-300) continue;
        off = Math.max(off, Math.abs(q) / (Math.sqrt(p * r) || 1));
        const t = Math.atan2(2 * q, p - r) / 2;
        const [c, s] = [Math.cos(t), Math.sin(t)];
        for (const M of [cols, V]) {
          const [x, y] = [M[i], M[j]];
          M[i] = x.map((a, k) => c * a + s * y[k]);
          M[j] = x.map((a, k) => -s * a + c * y[k]);
        }
      }
  }
  return cols
    .map((x, j) => {
      const s = Math.hypot(...x);
      return s < 1e-9 ? { s: 0, u: x.map(() => 0), v: V[j] } : { s, u: x.map((a) => a / s), v: V[j] };
    })
    .sort((x, y) => y.s - x.s);
}
/** The first k terms added up again. */
export const keep = (t: ReturnType<typeof terms>, k: number) => t[0].u.map((_, i) => t[0].v.map((_, j) => t.slice(0, k).reduce((x, { s, u, v }) => x + s * u[i] * v[j], 0)));

/** A = UP with a positive P. If A has no inverse, one of the possible U: with this one nothing is reflected. */
export function polar(m: Map2): { P: Map2; U: Map2; exact: boolean } {
  const { p, q, r } = products(m);
  const det = m.a * m.d - m.b * m.c;
  const e = Math.abs(det);
  const l = Math.sqrt(p + r + 2 * e);
  if (l < 1e-12) return { P: { a: 0, b: 0, c: 0, d: 0 }, U: { a: 1, b: 0, c: 0, d: 1 }, exact: false };
  const P = { a: (p + e) / l, b: q / l, c: q / l, d: (r + e) / l };
  // A plus or minus its adjugate transposed is a multiple of the nearest turn or reflection.
  const s = det < 0 ? -1 : 1;
  const U = { a: (m.a + s * m.d) / l, b: (m.b - s * m.c) / l, c: (m.c - s * m.b) / l, d: (m.d + s * m.a) / l };
  return { P, U, exact: e > 1e-9 };
}
/** The sum of the squares of the differences of the entries. */
export const apart = (m: Map2, n: Map2) => (m.a - n.a) ** 2 + (m.b - n.b) ** 2 + (m.c - n.c) ** 2 + (m.d - n.d) ** 2;
/** The angle from x to y, from -180 to 180 degrees. */
export const between = (x: Vec, y: Vec) => (Math.atan2(x[0] * y[1] - x[1] * y[0], x[0] * y[0] + x[1] * y[1]) * 180) / Math.PI;

/** Numbers with the normal distribution, the same ones for the same seed. */
export function normal(seed: number) {
  let s = (seed * 2654435761 + 1013904223) >>> 0;
  const next = () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  return () => Math.sqrt(-2 * Math.log(1 - next())) * Math.cos(2 * Math.PI * next());
}
/** The error ‖A - PA‖² for a table with these singular values and l random questions. The axes are taken as those of the coordinates. */
export function guess(sizes: number[], l: number, seed: number) {
  const draw = normal(seed);
  const basis: number[][] = [];
  for (let j = 0; j < l; j++) {
    let y = sizes.map((s) => s * draw());
    const size = Math.hypot(...y);
    for (let twice = 0; twice < 2; twice++)
      for (const b of basis) {
        const c = y.reduce((t, x, i) => t + x * b[i], 0);
        y = y.map((x, i) => x - c * b[i]);
      }
    const n = Math.hypot(...y);
    if (n > 1e-10 * size) basis.push(y.map((x) => x / n));
  }
  return Math.max(0, sizes.reduce((t, s, i) => t + s * s * (1 - basis.reduce((c, b) => c + b[i] * b[i], 0)), 0));
}
