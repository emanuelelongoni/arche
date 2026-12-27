// The mathematics of the pieces, without a page.
export const add = (a, b, k = 1) => [a[0] + k * b[0], a[1] + k * b[1]];
/** The point where the lines ab and cd cross, or null if they are parallel. */
export function cross(a, b, c, d) {
  const u = add(b, a, -1), v = add(d, c, -1), w = add(c, a, -1), det = u[0] * v[1] - u[1] * v[0];
  if (Math.abs(det) < 1e-9 * Math.hypot(...u) * Math.hypot(...v)) return null;
  return add(a, u, (w[0] * v[1] - w[1] * v[0]) / det);
}
/** The balance point of the weights x, √2·y, z in A, B, C: a point of the world without the middle. */
export function balance(A, B, C, [x, y, z]) {
  const w = [x, Math.SQRT2 * y, z], sum = w[0] + w[1] + w[2];
  return [0, 1].map((i) => (w[0] * A[i] + w[1] * B[i] + w[2] * C[i]) / sum);
}
/** Where the circle with the diameter from (0, 1) to (s, p) meets the level axis: the solutions of x² − sx + p = 0. */
export function carlyle(s, p) {
  const d = s * s - 4 * p;
  return d < 0 ? [] : d === 0 ? [s / 2] : [(s - Math.sqrt(d)) / 2, (s + Math.sqrt(d)) / 2];
}
/** The corners of the figure that one gets by going round the circle in chords, first from (1, 0) to `to`. */
export function round(to, n) {
  const all = [[1, 0]];
  for (let i = 1; i < n; i++) {
    const [x, y] = all[i - 1];
    all.push([x * to[0] - y * to[1], x * to[1] + y * to[0]]);
  }
  return all;
}
/** Two ladders of the lengths l > m in an alley of the width w: the heights they reach, and the height of the crossing. */
export function ladders(w, l = 3, m = 2) {
  const A = Math.sqrt(l * l - w * w), B = Math.sqrt(m * m - w * w);
  return { A, B, h: (A * B) / (A + B) };
}

// complex numbers as pairs
export const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
const over = (a, b) => {
  const n = b[0] * b[0] + b[1] * b[1];
  return [(a[0] * b[0] + a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n];
};
/** All zeros of the polynomial xⁿ + c[0]xⁿ⁻¹ + … by the method of Durand and Kerner. */
export function zeros(c) {
  const n = c.length, at = (x) => c.reduce((v, k) => add(mul(v, x), [k, 0]), [1, 0]);
  let z = Array.from({ length: n }, (_, i) => [2 * Math.cos(0.4 + (2 * Math.PI * i) / n), 2 * Math.sin(0.4 + (2 * Math.PI * i) / n)]);
  for (let k = 0; k < 300; k++) z = z.map((x, i) => add(x, over(at(x), z.reduce((v, y, j) => (j === i ? v : mul(v, add(x, y, -1))), [1, 0])), -1));
  const clean = (v) => (Math.abs(v) < 1e-10 ? 0 : v);
  return z.map((x) => x.map(clean)).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
}
export const ways = [[[0, 1], [2, 3]], [[0, 2], [1, 3]], [[0, 3], [1, 2]]];
/** The sum of the two products for one way to put four numbers into pairs. */
export const theta = (z, way) => way.map(([i, j]) => mul(z[i], z[j])).reduce((a, b) => add(a, b));

/** The numbers 1 … p − 1, sorted into groups that are reached from each other by multiplying with m modulo p. */
export function groups(p, m) {
  const seen = new Set(), all = [];
  for (let k = 1; k < p; k++) {
    if (seen.has(k)) continue;
    const g = [];
    for (let x = k; !seen.has(x); x = (x * m) % p) seen.add(x), g.push(x);
    all.push(g);
  }
  return all;
}
export const sum = (p, g) => g.reduce((s, k) => s + Math.cos((2 * Math.PI * k) / p), 0);
/** The three circles for 17 corners. Each choice is 0 (left crossing) or 1 (right crossing). */
export function seventeen([i, j, k]) {
  const A = carlyle(-1, -4)[i], C = carlyle(A, -1)[j], D = (C - 1) / (C + 1), t = carlyle(C, D)[k];
  const star = Math.round((Math.acos(t / 2) * 17) / (2 * Math.PI));
  return { A, C, D, t, star };
}
/** The crease that brings (a, 1) to (a + 2t, −1) has the slope t. Where does it bring q? */
export function fold(a, t, [x, y]) {
  const w = (2 * (t * x - a * t - t * t - y)) / (1 + t * t);
  return [x - t * w, y + w];
}
/** The height at which the upright line at x meets the circle, or null. */
export const height = (x) => (Math.abs(x) > 1 ? null : Math.sqrt(1 - x * x));
