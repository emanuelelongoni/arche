// Equal charges on the segment from -1 to 1 that push each other away with the force 1 / distance. The first and the last sit at the ends.
/** The force on each charge, to the right. */
export const forces = (x: number[]) => x.map((a, i) => x.reduce((s, b, j) => (i === j ? s : s + 1 / (a - b)), 0));
/** The geometric mean of all distances. */
export function mean(x: number[]): number {
  let [s, n] = [0, 0];
  for (let i = 0; i < x.length; i++) for (let j = 0; j < i; j++) [s, n] = [s + Math.log(Math.abs(x[i] - x[j])), n + 1];
  return Math.exp(s / n);
}
export const equal = (n: number) => Array.from({ length: n }, (_, i) => -1 + (2 * i) / (n - 1));
/** The shadows of points at equal distances on the circle, both ends of the segment included. */
export const shadows = (n: number) => Array.from({ length: n }, (_, i) => -Math.cos((i * Math.PI) / (n - 1)));
/** Where they come to rest: Newton's method for the inner charges, with steps that keep their order. */
export function rest(n: number): number[] {
  let x = shadows(n);
  for (let round = 0; round < 60; round++) {
    const f = forces(x);
    const m = n - 2;
    // The slopes of the forces, a symmetric matrix.
    const a = Array.from({ length: m }, (_, i) =>
      [...Array.from({ length: m }, (_, j) => (i === j ? -x.reduce((s, b, k) => (k === i + 1 ? s : s + 1 / (x[i + 1] - b) ** 2), 0) : 1 / (x[i + 1] - x[j + 1]) ** 2)), -f[i + 1]],
    );
    for (let i = 0; i < m; i++) for (let k = i + 1; k < m; k++) {
      const q = a[k][i] / a[i][i];
      for (let j = i; j <= m; j++) a[k][j] -= q * a[i][j];
    }
    const d = Array(m).fill(0);
    for (let i = m - 1; i >= 0; i--) d[i] = (a[i][m] - d.reduce((s, v, j) => (j > i ? s + a[i][j] * v : s), 0)) / a[i][i];
    x = x.map((v, i) => (i === 0 || i === n - 1 ? v : v + d[i - 1]));
    if (Math.max(...d.map(Math.abs), 0) < 1e-13) break;
  }
  return x;
}
