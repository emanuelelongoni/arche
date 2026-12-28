/** Symmetric real matrices: eigenvalues, cuts, and small ways to write them. */
export type V3 = [number, number, number];
export type Mat = number[][];

/** Eigenvalues of a symmetric matrix from the largest to the smallest, with orthonormal eigenvectors (Jacobi's rotations). */
export function eigen(a: Mat): { values: number[]; vectors: Mat } {
  const n = a.length;
  const m = a.map((r) => [...r]);
  const q: Mat = a.map((_, i) => a.map((_, j) => (i === j ? 1 : 0)));
  const size = Math.max(1, ...a.flat().map(Math.abs));
  for (let round = 0; round < 60; round++) {
    let off = 0;
    for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) off = Math.max(off, Math.abs(m[i][j]));
    if (off < 1e-14 * size) break;
    for (let i = 0; i < n; i++)
      for (let j = 0; j < i; j++) {
        if (Math.abs(m[i][j]) < 1e-300) continue;
        const h = (m[i][i] - m[j][j]) / (2 * m[i][j]);
        const t = (h < 0 ? -1 : 1) / (Math.abs(h) + Math.hypot(h, 1));
        const c = 1 / Math.hypot(t, 1);
        const s = t * c;
        for (let k = 0; k < n; k++) [m[k][i], m[k][j]] = [c * m[k][i] + s * m[k][j], c * m[k][j] - s * m[k][i]];
        for (let k = 0; k < n; k++) [m[i][k], m[j][k]] = [c * m[i][k] + s * m[j][k], c * m[j][k] - s * m[i][k]];
        for (let k = 0; k < n; k++) [q[k][i], q[k][j]] = [c * q[k][i] + s * q[k][j], c * q[k][j] - s * q[k][i]];
      }
  }
  const order = m.map((_, i) => i).sort((i, j) => m[j][j] - m[i][i]);
  return { values: order.map((i) => m[i][i]), vectors: order.map((i) => q.map((r) => r[i])) };
}

export const dot = (a: number[], b: number[]) => a.reduce((s, x, i) => s + x * b[i], 0);
export const value = (a: Mat, u: number[]) => dot(u, a.map((r) => dot(r, u)));
export const plus = (a: Mat, b: Mat, t = 1) => a.map((r, i) => r.map((x, j) => x + t * b[i][j]));
/** The matrix without one row and the column with the same number. */
export const without = (a: Mat, k: number) => a.filter((_, i) => i !== k).map((r) => r.filter((_, j) => j !== k));
export const near = (a: number, b: number) => Math.abs(a - b) < 1e-7;

/** Two unit vectors that span the plane perpendicular to the unit vector n, with n at right angles to both. */
export function plane([x, y, z]: V3): [V3, V3] {
  const flat = Math.hypot(x, y);
  const u: V3 = flat < 1e-9 ? [1, 0, 0] : [-y / flat, x / flat, 0];
  return [u, [y * u[2] - z * u[1], z * u[0] - x * u[2], x * u[1] - y * u[0]]];
}
/** The cut of the ellipsoid with these half-axes by the plane through the centre with the unit normal n: its two half-axes as vectors, the longer one first. */
export function cut(axes: V3, n: V3): { long: number; short: number; a: V3; b: V3 } {
  const [u, v] = plane(n);
  const q = (p: V3, r: V3) => p.reduce((s, x, i) => s + (x * r[i]) / axes[i] ** 2, 0);
  const { values, vectors } = eigen([[q(u, u), q(u, v)], [q(u, v), q(v, v)]]);
  const at = (k: number): V3 => {
    const r = 1 / Math.sqrt(values[k]);
    return [0, 1, 2].map((i) => r * (vectors[k][0] * u[i] + vectors[k][1] * v[i])) as V3;
  };
  return { long: 1 / Math.sqrt(values[1]), short: 1 / Math.sqrt(values[0]), a: at(1), b: at(0) };
}
/** A normal of a plane that cuts a circle. The half-axes belong to x, y, z in any order. */
export function circle(axes: V3): V3 {
  const [i, j, k] = [0, 1, 2].sort((p, q) => axes[q] - axes[p]);
  const f = (t: number) => 1 / axes[t] ** 2;
  const [x, z] = [Math.sqrt(Math.max(0, f(j) - f(i))), Math.sqrt(Math.max(0, f(k) - f(j)))];
  const l = Math.hypot(x, z);
  const n: V3 = [0, 0, 0];
  if (l < 1e-12) return [0, 0, 1];
  n[i] = x / l;
  n[k] = z / l;
  return n;
}
