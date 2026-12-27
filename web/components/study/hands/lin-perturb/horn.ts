/** From eigenvalues to a diagonal, one transfer at a time. */
import type { Mat } from "./forms.ts";

export type Step = { from: number; to: number; list: number[] };
const down = (x: number[]) => [...x].sort((a, b) => b - a);
const EPS = 1e-9;

/** The first k for which the k largest entries of d are together larger than the k largest of l, or 0. */
export function tooMuch(d: number[], l: number[]) {
  const [p, q] = [down(d), down(l)];
  let [s, t] = [0, 0];
  for (let k = 0; k < d.length; k++) {
    s += p[k];
    t += q[k];
    if (s > t + EPS) return k + 1;
  }
  return 0;
}

/** Transfers that lead from the decreasing list l to the decreasing list d, which it majorises. */
export function transfers(l: number[], d: number[]): Step[] {
  const x = [...l];
  const steps: Step[] = [];
  for (;;) {
    let j = x.length - 1;
    while (j >= 0 && !(x[j] > d[j] + EPS)) j--;
    if (j < 0) return steps;
    let k = j + 1;
    while (k < x.length && !(x[k] < d[k] - EPS)) k++;
    if (k === x.length) return steps;
    const c = Math.min(x[j] - d[j], d[k] - x[k]);
    x[j] -= c;
    x[k] += c;
    steps.push({ from: j, to: k, list: [...x] });
  }
}

/** The symmetric matrix after turning the basis vectors j and k in their plane so that the entry at j becomes v. */
export function turn(a: Mat, j: number, k: number, v: number): Mat {
  const [half, c] = [(a[j][j] - a[k][k]) / 2, a[j][k]];
  const r = Math.hypot(half, c);
  if (r < EPS) return a;
  const f = (Math.atan2(c, half) - Math.acos(Math.max(-1, Math.min(1, (v - (a[j][j] + a[k][k]) / 2) / r)))) / 2;
  const [p, q] = [Math.cos(f), Math.sin(f)];
  const m = a.map((x) => [...x]);
  for (const x of m) [x[j], x[k]] = [p * x[j] + q * x[k], p * x[k] - q * x[j]];
  [m[j], m[k]] = [m[j].map((x, i) => p * x + q * m[k][i]), m[k].map((x, i) => p * x - q * m[j][i])];
  return m;
}

/** A symmetric matrix with the eigenvalues l, decreasing, and the diagonal d in the given order, if there is one. */
export function matrix(l: number[], d: number[]): Mat | null {
  if (tooMuch(d, l) || Math.abs(l.reduce((s, x) => s + x, 0) - d.reduce((s, x) => s + x, 0)) > EPS) return null;
  const order = d.map((_, i) => i).sort((i, j) => d[j] - d[i]);
  let a: Mat = l.map((x, i) => l.map((_, j) => (i === j ? x : 0)));
  for (const s of transfers(l, order.map((i) => d[i]))) a = turn(a, s.from, s.to, s.list[s.from]);
  const at = d.map((_, i) => order.indexOf(i));
  return at.map((i) => at.map((j) => a[i][j]));
}
