/** Ripples: a direction that swings to both sides by the angle a·cos(2πs), so that its mean keeps the old direction.
 *
 * The names are those of the entries geo.ripples.swing, geo.ripples.longer-curve and geo.ripples.ripple. */

type V3 = [number, number, number];

/** The mean of cos(a cos 2πs) over one swing. For a smooth function with a period, equal steps are as good as exact. */
export function mean(a: number) {
  let sum = 0;
  for (let i = 0; i < 64; i++) sum += Math.cos(a * Math.cos((2 * Math.PI * i) / 64));
  return sum / 64;
}

/** The only width a between 0 and π with mean(a) = 1/r, for r ≥ 1. */
export function width(r: number) {
  let [lo, hi] = [0, Math.PI];
  for (let i = 0; i < 50; i++) {
    const a = (lo + hi) / 2;
    if (mean(a) > 1 / r) lo = a;
    else hi = a;
  }
  return lo;
}

/** The way of a rippling point against the old one within one swing: the integral of r·exp(iθ) - 1 from 0 to k/n, for k = 0, …, n. */
export function excursion(r: number, n: number): [number, number][] {
  const a = width(r);
  const at = (s: number): [number, number] => {
    const t = a * Math.cos(2 * Math.PI * s);
    return [r * Math.cos(t) - 1, r * Math.sin(t)];
  };
  const way: [number, number][] = [[0, 0]];
  for (let k = 0; k < n; k++) {
    const [p, q, m] = [at(k / n), at((k + 1) / n), at((k + 0.5) / n)];
    const [x, y] = way[k];
    way.push([x + (p[0] + 4 * m[0] + q[0]) / (6 * n), y + (p[1] + 4 * m[1] + q[1]) / (6 * n)]);
  }
  return way;
}

/** The circle of radius 1 with `count` ripples that are to make it r times as long, the farthest that a point has moved, and the true length against that of the circle. */
export function wire(count: number, r: number, perRipple = 48) {
  const way = excursion(r, perRipple);
  const points: [number, number][] = [];
  let far = 0;
  for (let j = 0; j < count; j++)
    for (let k = 0; k < perRipple; k++) {
      const t = (2 * Math.PI * (j + k / perRipple)) / count;
      // The velocity of the circle is 2πi times the point, for one round in the time 1.
      const [x, y] = way[k].map((v) => (2 * Math.PI * v) / count);
      far = Math.max(far, Math.hypot(x, y));
      const [u, v] = [1 - y, x];
      points.push([u * Math.cos(t) - v * Math.sin(t), u * Math.sin(t) + v * Math.cos(t)]);
    }
  const length = points.reduce((sum, p, i) => sum + Math.hypot(p[0] - points.at(i - 1)![0], p[1] - points.at(i - 1)![1]), 0) / (2 * Math.PI);
  return { points, far, length };
}

/** The three directions, and what a matrix (a b; b d) asks of each of them. */
export const DIRECTIONS = [
  [1, 0],
  [1, 2],
  [1, -2],
] as const;
export const shares = (a: number, b: number, d: number) => [a - d / 4, d / 8 + b / 4, d / 8 - b / 4];

/** A ring over a grid of nu by nv points of the square, three numbers for each point. */
export interface Ring {
  nu: number;
  nv: number;
  at: Float64Array;
}

/** A round tyre: R from the middle of the hole to the middle of the tube, a the radius of the tube. */
export function tyre(nu: number, nv: number, R: number, a: number): Ring {
  const at = new Float64Array(3 * nu * nv);
  for (let i = 0; i < nu; i++)
    for (let j = 0; j < nv; j++) {
      const [u, v] = [(2 * Math.PI * i) / nu, (2 * Math.PI * j) / nv];
      const w = R + a * Math.cos(v);
      at.set([w * Math.cos(u), w * Math.sin(u), a * Math.sin(v)], 3 * (i * nv + j));
    }
  return { nu, nv, at };
}

/** Both partial derivatives at a point of the grid, from two neighbours on each side. */
export function slopes({ nu, nv, at }: Ring, i: number, j: number): [V3, V3] {
  const k = (p: number, q: number) => 3 * (((p + nu) % nu) * nv + ((q + nv) % nv));
  const slope = (n: number, a: number, b: number, c: number, d: number): V3 => {
    const one = (x: number) => ((8 * (at[a + x] - at[b + x]) - (at[c + x] - at[d + x])) * n) / 12;
    return [one(0), one(1), one(2)];
  };
  return [slope(nu, k(i + 1, j), k(i - 1, j), k(i + 2, j), k(i - 2, j)), slope(nv, k(i, j + 1), k(i, j - 1), k(i, j + 2), k(i, j - 2))];
}

export const dot = (a: V3, b: V3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a: V3, b: V3): V3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];

/** The integral of exp(i a cos 2πy) from 0 to s, from a table over a and s. */
const [ROWS, COLS, TOP] = [260, 256, 2.6];
let table: Float64Array | null = null;
function swung(a: number, s: number): [number, number] {
  if (!table) {
    table = new Float64Array(2 * (ROWS + 1) * (COLS + 1));
    for (let i = 0; i <= ROWS; i++)
      for (let j = 0; j < COLS; j++) {
        const t = ((i * TOP) / ROWS) * Math.cos((2 * Math.PI * (j + 0.5)) / COLS);
        const k = 2 * (i * (COLS + 1) + j);
        table[k + 2] = table[k] + Math.cos(t) / COLS;
        table[k + 3] = table[k + 1] + Math.sin(t) / COLS;
      }
  }
  const x = Math.min((a / TOP) * ROWS, ROWS - 1e-9);
  const y = s * COLS;
  const [i, j] = [Math.floor(x), Math.floor(y)];
  const [f, g] = [x - i, y - j];
  const k = 2 * (i * (COLS + 1) + j);
  const l = k + 2 * (COLS + 1);
  const mix = (c: number) => (1 - f) * ((1 - g) * table![k + c] + g * table![k + 2 + c]) + f * ((1 - g) * table![l + c] + g * table![l + 2 + c]);
  return [mix(0), mix(1)];
}

/** width(r) for many r: from a table of 1/r against the width. */
const MEANS = Array.from({ length: 521 }, (_, i) => mean(i / 200));
function quickWidth(r: number) {
  const m = 1 / r;
  let [lo, hi] = [0, MEANS.length - 1];
  while (hi - lo > 1) {
    const k = (lo + hi) >> 1;
    if (MEANS[k] > m) lo = k;
    else hi = k;
  }
  // The mean falls like a parabola from 1, so near 0 the square of the width is what grows evenly.
  const t = (MEANS[lo] - m) / (MEANS[lo] - MEANS[hi]);
  return Math.sqrt((lo * lo + t * (hi * hi - lo * lo)) / 40000);
}

/** One set of ripples across the direction p. At each point `add` says how much is added to the square of a length: ρ·(p·w)² for the vector w of the square. */
export function ripple(ring: Ring, p: readonly [number, number], count: number, add: (E: number, F: number, G: number) => number): Ring {
  const { nu, nv, at } = ring;
  const next = new Float64Array(at.length);
  for (let i = 0; i < nu; i++)
    for (let j = 0; j < nv; j++) {
      const [a, b] = slopes(ring, i, j);
      const [E, F, G] = [dot(a, a), dot(a, b), dot(b, b)];
      const det = E * G - F * F;
      const [x, y] = [(G * p[0] - F * p[1]) / det, (E * p[1] - F * p[0]) / det];
      const T: V3 = [x * a[0] + y * b[0], x * a[1] + y * b[1], x * a[2] + y * b[2]];
      const n = cross(a, b);
      const [t2, size] = [dot(T, T), Math.sqrt(dot(n, n))];
      const r = Math.sqrt(1 + Math.max(0, add(E, F, G)) * t2);
      const s = count * ((p[0] * i) / nu + (p[1] * j) / nv);
      const phase = s - Math.floor(s);
      const [re, im] = swung(quickWidth(r), phase);
      const [along, up] = [(r * re - phase) / t2 / count, (r * im) / (Math.sqrt(t2) * size * count)];
      const k = 3 * (i * nv + j);
      for (let c = 0; c < 3; c++) next[k + c] = at[k + c] + along * T[c] + up * n[c];
    }
  return { nu, nv, at: next };
}

/** The least and the greatest length, in space, of the lines of the square around the hole (v fixed) and around the tube (u fixed). On the square all of them have the length 1. */
export function lines({ nu, nv, at }: Ring) {
  const step = (k: number, l: number) => Math.hypot(at[3 * k] - at[3 * l], at[3 * k + 1] - at[3 * l + 1], at[3 * k + 2] - at[3 * l + 2]);
  const hole = Array.from({ length: nv }, (_, j) => Array.from({ length: nu }, (_, i) => step(i * nv + j, ((i + 1) % nu) * nv + j)).reduce((a, b) => a + b));
  const tube = Array.from({ length: nu }, (_, i) => Array.from({ length: nv }, (_, j) => step(i * nv + j, i * nv + ((j + 1) % nv))).reduce((a, b) => a + b));
  const ends = (all: number[]): [number, number] => [Math.min(...all), Math.max(...all)];
  return { hole: ends(hole), tube: ends(tube) };
}
