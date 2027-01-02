// The mathematics of the pieces.

/** The numbers of plus signs, minus signs and zeros of the form with the symmetric table A. Jacobi's rotations. */
export function signs(A) {
  const M = A.map((r) => [...r]), n = M.length, size = Math.max(1, ...M.flat().map(Math.abs));
  for (let round = 0; round < 60; round++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
    if (Math.abs(M[p][q]) < 1e-14 * size) continue;
    const th = 0.5 * Math.atan2(2 * M[p][q], M[q][q] - M[p][p]), c = Math.cos(th), s = Math.sin(th);
    for (let k = 0; k < n; k++) { const a = M[k][p], b = M[k][q]; (M[k][p] = c * a - s * b), (M[k][q] = s * a + c * b); }
    for (let k = 0; k < n; k++) { const a = M[p][k], b = M[q][k]; (M[p][k] = c * a - s * b), (M[q][k] = s * a + c * b); }
  }
  const d = M.map((r, i) => r[i]), e = 1e-9 * size;
  return [d.filter((x) => x > e).length, d.filter((x) => x < -e).length, d.filter((x) => Math.abs(x) <= e).length];
}

// Distances between the places 0, ..., n: twice the table of the form
export const distances = (d) => d.slice(1).map((_, i) => d.slice(1).map((_, j) => d[0][i + 1] ** 2 + d[0][j + 1] ** 2 - d[i + 1][j + 1] ** 2));
export const badTriangle = (d) => { for (let i = 0; i < d.length; i++) for (let j = i + 1; j < d.length; j++) for (let k = j + 1; k < d.length; k++) { const [a, b, c] = [d[i][j], d[i][k], d[j][k]].sort((x, y) => x - y); if (a + b < c) return [i, j, k]; } return null; };

// The clock of somebody who moves straight by (t, x)
export const clock = (t, x) => Math.sqrt(Math.max(0, t * t - x * x));

// Hermite's form for t^3 + pt + q
export const hermite = (p, q) => [[3, 0, -2 * p], [0, -2 * p, -3 * q], [-2 * p, -3 * q, 2 * p * p]];

/** The vote: how many choices of guests contain an even number of pairs that know each other. */
export function even(m, pairs) {
  let n = 0;
  for (let v = 0; v < 1 << m; v++) n += pairs.reduce((s, [i, j]) => s ^ ((v >> i) & (v >> j) & 1), 0) ^ 1;
  return n;
}

// The landscape of a form [a, h, c] over the whole numbers
export const at = ([a, h, c], [x, y]) => a * x * x + h * x * y + c * y * y;
export const plus = ([a, b], [c, d]) => [a + c, b + d], minus = ([a, b], [c, d]) => [a - c, b - d];
export const roads = { ru: ([u, w]) => [u, plus(u, w)], rd: ([u, w]) => [plus(u, w), w], lu: ([u, w]) => [u, minus(w, u)], ld: ([u, w]) => [minus(u, w), w] };
/** One step along the river, where q(u) > 0 > q(w). */
export const downstream = (q, [u, w]) => (at(q, plus(u, w)) > 0 ? [plus(u, w), w] : [u, plus(u, w)]);
