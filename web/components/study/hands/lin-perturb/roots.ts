/** Eigenvalues of a real matrix with three rows, some of which may be complex, and its discs. */
import type { Mat } from "./forms.ts";

export type C = { re: number; im: number };

/** The roots of t³ + bt² + ct + d, the real one that is found first, then the two others. */
export function cubic(b: number, c: number, d: number): C[] {
  // Three equal roots, which a search would find only roughly.
  if (b * b === 3 * c && b * c === 9 * d) return [0, 1, 2].map(() => ({ re: -b / 3 + 0, im: 0 }));
  const p = (t: number) => ((t + b) * t + c) * t + d;
  const far = 1 + Math.max(Math.abs(b), Math.abs(c), Math.abs(d));
  // Of the real roots take an outermost one: from the side on which the inflection lies.
  const mid = -b / 3;
  let [lo, hi] = p(mid) > 0 ? [-far, mid] : [mid, far];
  for (let i = 0; i < 200 && hi - lo > 0; i++) {
    const m = (lo + hi) / 2;
    if (m === lo || m === hi) break;
    if (p(m) > 0) hi = m;
    else lo = m;
  }
  const r = Math.abs(p(lo)) < Math.abs(p(hi)) ? lo : hi;
  const [e, f] = [b + r, c + r * (b + r)];
  const q = e * e - 4 * f;
  const size = Math.max(1, e * e, Math.abs(f));
  const w = Math.abs(q) < 1e-9 * size ? 0 : Math.sqrt(Math.abs(q)) / 2;
  const rest: C[] = q >= 0 || w === 0 ? [{ re: -e / 2 + w, im: 0 }, { re: -e / 2 - w, im: 0 }] : [{ re: -e / 2, im: w }, { re: -e / 2, im: -w }];
  return [{ re: r, im: 0 }, ...rest];
}

export function eigenvalues(a: Mat): C[] {
  const minor = (i: number, j: number) => a[i][i] * a[j][j] - a[i][j] * a[j][i];
  const det = a[0][0] * minor(1, 2) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
  return cubic(-(a[0][0] + a[1][1] + a[2][2]), minor(0, 1) + minor(0, 2) + minor(1, 2), -det);
}

/** The radii of the discs of the rows, or of the columns, in the units s. */
export const radii = (a: Mat, s: number[], columns = false) =>
  a.map((_, i) => a.reduce((r, _, j) => (i === j ? r : r + (columns ? (Math.abs(a[j][i]) * s[i]) / s[j] : (Math.abs(a[i][j]) * s[j]) / s[i])), 0));

/** The parts of the union of the discs, as lists of indices. Discs that touch belong together. */
export function parts(a: Mat, r: number[]): number[][] {
  const part = r.map((_, i) => i);
  for (let round = 0; round < r.length; round++)
    r.forEach((_, i) => r.forEach((_, j) => Math.abs(a[i][i] - a[j][j]) <= r[i] + r[j] + 1e-9 && (part[i] = part[j] = Math.min(part[i], part[j]))));
  return [...new Set(part)].map((k) => r.map((_, i) => i).filter((i) => part[i] === k));
}
