// The mathematics of the pieces. A complex number is a pair [x, y].
const T = 2 * Math.PI;
export const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
export const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
export const times = (r, a) => [r * a[0], r * a[1]];
export const size = (a) => Math.hypot(a[0], a[1]);
/** The turn by the part t of a full turn. */
export const turn = (t) => [Math.cos(T * t), Math.sin(T * t)];
export const total = (list) => list.reduce(add, [0, 0]);
export const centre = (z) => times(1 / z.length, total(z));

/** The rule with the numbers a: each place gets the same combination of the places after it. */
export const rule = (a, z) => z.map((_, j) => total(a.map((w, m) => mul(w, z[(j + m) % z.length]))));
export const factor = (a, k, n) => total(a.map((w, m) => mul(w, turn((m * k) / n))));
export const midpoints = (z) => rule([[0.5, 0], [0.5, 0]], z);
export const pure = (n, k) => Array.from({ length: n }, (_, j) => turn((j * k) / n));
export const shares = (z) => z.map((_, k) => times(1 / z.length, total(z.map((p, j) => mul(p, turn((-j * k) / z.length))))));
export const fromShares = (c) => c.map((_, j) => total(c.map((s, k) => mul(s, turn((j * k) / c.length)))));
/** Area of a ring, positive against the clock. */
export const area = (z) => z.reduce((s, p, j) => s + (p[0] * z[(j + 1) % z.length][1] - p[1] * z[(j + 1) % z.length][0]) / 2, 0);

/** The point about which the turn by k n-ths takes p to q. For k = 1 it is on the left of the way from p to q. */
export const tip = (p, q, k, n) => {
  const w = turn(k / n), d = [1 - w[0], -w[1]], up = add(q, times(-1, mul(w, p))), s = d[0] ** 2 + d[1] ** 2;
  return times(1 / s, mul(up, [d[0], -d[1]]));
};
export const tips = (z, k) => z.map((p, j) => tip(p, z[(j + 1) % z.length], k, z.length));
/** Napoleon: the triangles stand outside or inside, whichever way the triangle runs. */
export const napoleon = (z, outside) => tips(z, area(z) > 0 === outside ? 2 : 1);

/** Factor of the camera with the arc l for the pure pattern n. */
export const camera = (n, l) => (n ? Math.sin(Math.PI * n * l) / (Math.PI * n * l) : 1);
/** A real pattern: a list of [n, height, shift]. */
export const pattern = (list) => (x) => list.reduce((s, [n, h, p]) => s + h * Math.cos(T * (n * x - p)), 0);
export const blurred = (list, l) => pattern(list.map(([n, h, p]) => [n, h * camera(n, l), p]));

/** The numbers of Pascal's row 2N, divided by the one in the middle. */
export const pascal = (N, n) => {
  let q = 1;
  for (let j = 1; j <= Math.abs(n); j++) q *= (N - Math.abs(n) + j) / (N + j);
  return Math.abs(n) > N ? 0 : q;
};
export const hill = (N, t) => {
  let m = 1;
  for (let j = 1; j <= N; j++) m *= (2 * j) / (2 * j - 1);
  return m * Math.cos(Math.PI * t) ** (2 * N);
};
/** A continuous pattern with corners. */
const corners = [[0, 0.1], [0.12, 0.15], [0.2, 0.9], [0.3, 0.35], [0.45, 0.35], [0.5, 0.7], [0.72, 0.62], [0.8, 0.05], [1, 0.1]];
export const mountains = (x) => {
  const u = x - Math.floor(x), i = corners.findIndex(([a], j) => u < corners[j + 1][0]), [a, p] = corners[i], [b, q] = corners[i + 1];
  return p + ((u - a) / (b - a)) * (q - p);
};
const M = 2000, some = {};
const shareOf = (n) => (some[n] ??= times(1 / M, total(Array.from({ length: M }, (_, i) => times(mountains(i / M), turn((-n * i) / M))))));
/** The average of the mountains with the hill as weight, from the shares. */
export const smoothed = (N, x) => {
  let s = shareOf(0)[0];
  for (let n = 1; n <= N; n++) s += 2 * pascal(N, n) * mul(shareOf(n), turn(n * x))[0];
  return s;
};

export const doubling = Math.log10(2);
/** The first digit that belongs to a place on the ring. */
export const digit = (x) => Math.min(9, Math.floor(10 ** (x - Math.floor(x)) + 1e-9));
export const due = (d) => Math.log10((d + 1) / d);
export const counts = (alpha, N) => {
  const c = Array(10).fill(0);
  for (let k = 0; k < N; k++) c[digit(k * alpha)]++;
  return c;
};

export const strokes = (A, B, N) => {
  const s = Array(N).fill(0);
  for (const a of A) for (const b of B) s[(a + b) % N]++;
  return s;
};
export const loud = (A, k, N) => {
  const v = size(total(A.map((a) => turn((a * k) / N))));
  return v < 1e-9 ? 0 : v;
};

/** The pattern of the last piece, up to 20 crests, and a fixed grain between -1 and 1 for each. */
export const wires = Array.from({ length: 20 }, (_, i) => [i + 1, [0.3, 0.24, 0.1, 0.2, 0.05, 0.12, 0.09, 0.03, 0.1, 0.06, 0.02, 0.07, 0.05, 0.03, 0.06, 0.02, 0.04, 0.05, 0.02, 0.04][i], (i * 0.37 + 0.1) % 1]);
export const arc = Math.SQRT1_2;
const grains = wires.map(([n]) => Math.cos(n * n * 1.7 + 0.4));
/** What division gives if each wave of the blurred picture has the grain eps. */
export const recovered = (eps) => {
  const f = pattern(wires), wrong = pattern(wires.map(([n, , p], i) => [n, (eps * grains[i]) / camera(n, arc), p + 0.21]));
  return (x) => f(x) + wrong(x);
};
export const grainy = (eps) => {
  const f = blurred(wires, arc), g = pattern(wires.map(([n, , p], i) => [n, eps * grains[i], p + 0.21]));
  return (x) => f(x) + g(x);
};
