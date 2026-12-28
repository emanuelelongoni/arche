// Quadratic forms ax² + 2hxy + cy² with whole coefficients, and symmetric matrices of size three.
import { QQ, q as Q, type Q as Ratio } from "../lin-shared/exact.ts";

export type P2 = [number, number];
export type Form = { a: number; h: number; c: number };
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const pair = ({ a, h, c }: Form, v: P2, w: P2) => a * v[0] * w[0] + h * (v[0] * w[1] + v[1] * w[0]) + c * v[1] * w[1] || 0;
export const square = (f: Form, v: P2) => pair(f, v, v) || 0;
export const disc = ({ a, h, c }: Form) => a * c - h * h || 0;
/** The shortest whole vector that is perpendicular to e for the form, or null if all are. */
export function across({ a, h, c }: Form, e: P2): P2 | null {
  const [p, q] = [a * e[0] + h * e[1], h * e[0] + c * e[1]];
  const g = gcd(p, q);
  if (!g) return null;
  const s = q > 0 || (q === 0 && p < 0) ? -1 : 1;
  return [(s * q) / g || 0, (-s * p) / g || 0];
}
/** How many plus signs and minus signs a form in two variables has. */
export function signs(f: Form): { plus: number; minus: number } {
  const d = disc(f);
  if (d < 0) return { plus: 1, minus: 1 };
  const t = f.a + f.c;
  const n = d > 0 ? 2 : t ? 1 : 0;
  return t > 0 ? { plus: n, minus: 0 } : { plus: 0, minus: n };
}
/** The curve on which the form has the value l, in polar coordinates around 0: its pieces inside the radius `far`. */
export function level(f: Form, l: number, far: number): P2[][] {
  const N = 720;
  const out: P2[][] = [[]];
  const at = (i: number) => {
    const t = (i * 2 * Math.PI) / N;
    const u: P2 = [Math.cos(t), Math.sin(t)];
    const s = square(f, u) / l;
    const r = s > 1e-9 ? 1 / Math.sqrt(s) : Infinity;
    return { u, r, near: r <= far };
  };
  const put = (i: number) => {
    const { u, r } = at(i);
    out.at(-1)!.push([u[0] * r, u[1] * r]);
  };
  // Near its asymptotes a hyperbola runs far between two samples: find the place where it leaves the radius.
  const edge = (inside: number, outside: number) => {
    for (let n = 0; n < 40; n++) {
      const m = (inside + outside) / 2;
      if (at(m).near) inside = m;
      else outside = m;
    }
    return inside;
  };
  for (let i = 0; i <= N; i++) {
    const [here, before] = [at(i).near, i > 0 && at(i - 1).near];
    if (here && i > 0 && !before) put(edge(i, i - 1));
    if (here) put(i);
    if (!here && before) {
      put(edge(i - 1, i));
      out.push([]);
    }
  }
  return out.filter((x) => x.length > 1);
}

/** A symmetric matrix of size three: the entries (1,1), (1,2), (1,3), (2,2), (2,3), (3,3). */
export type Sym3 = [number, number, number, number, number, number];
export const full = ([a, b, c, d, e, f]: Sym3) => [[a, b, c], [b, d, e], [c, e, f]];
export const value3 = (m: number[][], x: number[]) => x.reduce((s, xi, i) => s + x.reduce((t, xj, j) => t + xi * xj * m[i][j], 0), 0) || 0;
export const corners = (m: number[][]) => [m[0][0], m[0][0] * m[1][1] - m[0][1] ** 2, m[0][0] * (m[1][1] * m[2][2] - m[1][2] ** 2) - m[0][1] * (m[0][1] * m[2][2] - m[1][2] * m[0][2]) + m[0][2] * (m[0][1] * m[1][2] - m[1][1] * m[0][2])].map((d) => d || 0);
/** Coefficients in some basis in which the form is diagonal, by completing squares with exact fractions. */
export function diagonal(m: number[][]): Ratio[] {
  let A = m.map((r) => r.map((x) => Q(x)));
  const out: Ratio[] = [];
  while (A.length) {
    let i = A.findIndex((r, k) => r[k][0]);
    if (i < 0) {
      const at = A.flatMap((r, k) => r.flatMap((x, l) => (x[0] ? [[k, l]] : [])))[0];
      if (!at) return [...out, ...A.map(() => Q(0))];
      // No square to begin with: add the second vector to the first.
      const [k, l] = at;
      A = A.map((r, x) => (x === k ? r.map((e, y) => QQ.add(e, A[l][y])) : r));
      A = A.map((r) => r.map((e, y) => (y === k ? QQ.add(e, r[l]) : e)));
      i = k;
    }
    const d = A[i][i];
    out.push(d);
    const row = A[i];
    A = A.flatMap((r, x) => (x === i ? [] : [r.flatMap((e, y) => (y === i ? [] : [QQ.add(e, QQ.neg(QQ.mul(QQ.mul(r[i], row[y]), QQ.inv(d))))]))]));
  }
  return out;
}
/** The shortest whole vector, not 0, with a value that is not positive, or below 0. */
export function witness(m: number[][], below: boolean): number[] | null {
  const up = Array.from({ length: 13 }, (_, i) => i - 6);
  return (
    up
      .flatMap((x) => up.flatMap((y) => up.map((z) => [x, y, z])))
      .filter((v) => v.some(Boolean) && (below ? value3(m, v) < 0 : value3(m, v) <= 0))
      .sort((a, b) => a.reduce((s, x) => s + x * x, 0) - b.reduce((s, x) => s + x * x, 0) || b.join().localeCompare(a.join()))[0] ?? null
  );
}
