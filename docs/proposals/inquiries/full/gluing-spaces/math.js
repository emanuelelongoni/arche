// The mathematics behind the pieces, without a page, so that check.mjs can test it.
const TAU = 2 * Math.PI;
export const mod = (x, n = 1) => ((x % n) + n) % n;

// ---- The band. A cut begins at the height h (0 < h < 1) and is followed until it closes.
/** The parts of a strip whose ends are glued as they are, or upside down: [{ rounds, width, layers: [[from, to], …] }]. */
export function parts(h, flip) {
  if (!flip) return [{ rounds: 1, width: h, layers: [[0, h]] }, { rounds: 1, width: 1 - h, layers: [[h, 1]] }];
  const k = Math.min(h, 1 - h);
  if (Math.abs(k - 0.5) < 1e-9) return [{ rounds: 2, width: 0.5, layers: [[0, 0.5], [0.5, 1]] }];
  return [{ rounds: 1, width: 1 - 2 * k, layers: [[k, 1 - k]] }, { rounds: 2, width: k, layers: [[0, k], [1 - k, 1]] }];
}
/** The band in space: u in [0, 1] along the strip, v in [0, 1] across. */
export const band = (u, v, flip) => {
  const a = TAU * u, b = flip ? a / 2 : 0, w = (v - 0.5) * 0.9, r = 1 + w * Math.sin(b);
  return [r * Math.cos(a), r * Math.sin(a), w * Math.cos(b)];
};

// ---- The screen: a flag at [x, y, m] with m = 1 or -1 for its mirror image. `rule` says for each pair of edges whether it is glued upside down.
export const rules = { torus: [false, false], klein: [true, false], both: [true, true] };
/** Move the flag into the square again: [x, y, sx, sy], where sx, sy = ±1 say how its two axes lie. */
export function wrap([x, y, sx, sy], rule) {
  const [side, top] = rules[rule], crossed = [];
  for (let k = 0; k < 40; k++) {
    if (x > 1 || x < 0) crossed.push(x > 1 ? "right" : "left"), (x += x > 1 ? -1 : 1), side && ((y = 1 - y), (sy = -sy));
    else if (y > 1 || y < 0) crossed.push(y > 1 ? "top" : "bottom"), (y += y > 1 ? -1 : 1), top && ((x = 1 - x), (sx = -sx));
    else break;
  }
  return { at: [x, y, sx, sy], crossed };
}

// ---- Chords. Notes are numbers modulo 1.
/** The name of a chord in the strip 0 <= m < 1/2, 0 <= d <= 1: m the middle of the way from one note up to the other, d its length. */
export function chord(x, y) {
  let d = mod(y - x), m = mod(x + d / 2);
  if (m >= 0.5) (m -= 0.5), (d = 1 - d);
  return [m, d];
}
export const notes = ([m, d]) => [mod(m - d / 2), mod(m + d / 2)];

// ---- Rectangles on a closed curve through given points.
/** A smooth closed curve through the points; t in [0, 1). */
export function curve(points) {
  const n = points.length;
  return (t) => {
    const s = mod(t) * n, i = Math.floor(s) % n, f = s - Math.floor(s), p = [-1, 0, 1, 2].map((k) => points[mod(i + k, n)]);
    return [0, 1].map((c) => p[1][c] + 0.5 * f * (p[2][c] - p[0][c] + f * (2 * p[0][c] - 5 * p[1][c] + 4 * p[2][c] - p[3][c] + f * (3 * (p[1][c] - p[2][c]) + p[3][c] - p[0][c]))));
  };
}
/** Does a closed polygon cross itself? */
export function crosses(P) {
  const n = P.length, side = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  for (let i = 0; i < n; i++)
    for (let j = i + 2; j < n; j++) {
      if (i === 0 && j === n - 1) continue;
      const [a, b, c, d] = [P[i], P[i + 1], P[j], P[(j + 1) % n]];
      if (side(a, b, c) * side(a, b, d) < 0 && side(c, d, a) * side(c, d, b) < 0) return true;
    }
  return false;
}
/** Where a pair lands: above its middle, as high as its distance. */
export const lift = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2, Math.hypot(p[0] - q[0], p[1] - q[1])];
/** Rectangles on the curve: [{ t: [a, b, c, d], p: four corners in order, side: short / long }], from thin to square. */
export function rectangles(g, n = 72) {
  const P = Array.from({ length: n }, (_, i) => g(i / n)), size = Math.max(...P.map((p) => Math.hypot(p[0] - P[0][0], p[1] - P[0][1])));
  const cell = size / 14, bins = new Map(), all = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
    const v = lift(P[i], P[j]);
    if (v[2] < size * 0.12) continue;
    const k = v.map((x) => Math.round(x / cell));
    all.push([i, j, v, k]);
    const key = k.join();
    bins.has(key) ? bins.get(key).push(all.length - 1) : bins.set(key, [all.length - 1]);
  }
  const found = new Map(), gap = (i, j) => Math.min(mod(i - j, n), mod(j - i, n));
  const miss = (t) => {
    const [a, b, c, d] = t.map(g), u = lift(a, c), v = lift(b, d);
    return [u[0] - v[0], u[1] - v[1], u[2] - v[2]];
  };
  let tried = 0;
  all.forEach(([i, j, v, k], me) => {
    if (tried > 1600) return;
    for (const you of bins.get(k.join())) {
      if (you <= me) continue;
      const [a, b] = all[you];
      if (Math.min(gap(i, a), gap(i, b), gap(j, a), gap(j, b)) < 3) continue;
      if (++tried > 1600) return;
      const t = polish(miss, [i / n, a / n, j / n, b / n], size);
      if (!t) continue;
      const p = t.map(g), w = Math.hypot(p[0][0] - p[1][0], p[0][1] - p[1][1]), h = Math.hypot(p[1][0] - p[2][0], p[1][1] - p[2][1]);
      if (Math.min(w, h) < size * 0.06) continue;
      const m = lift(p[0], p[2]), key = [...m.map((x) => Math.round((x / size) * 60)), Math.round((60 * Math.min(w, h)) / size)].join();
      if (!found.has(key)) found.set(key, { t, p, side: Math.min(w, h) / Math.max(w, h) });
    }
  });
  return [...found.values()].sort((a, b) => a.side - b.side);
}
/** Newton's method for three conditions and four unknowns: each step is the shortest that would do. */
function polish(f, t, size) {
  for (let k = 0; k < 8; k++) {
    const y = f(t);
    if (Math.hypot(...y) < 1e-9 * size) return t;
    const e = 1e-6, J = t.map((_, i) => f(t.map((x, j) => (i === j ? x + e : x))).map((v, r) => (v - y[r]) / e));
    const A = [0, 1, 2].map((r) => [0, 1, 2].map((c) => J.reduce((s, col) => s + col[r] * col[c], 0))), z = solve(A, y);
    if (!z) return null;
    const step = J.map((col) => col[0] * z[0] + col[1] * z[1] + col[2] * z[2]);
    if (Math.max(...step.map(Math.abs)) > 0.08) return null;
    t = t.map((x, i) => x - step[i]);
  }
  return Math.hypot(...f(t)) < 1e-7 * size ? t : null;
}
const det = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
function solve(A, y) {
  const D = det(...A);
  if (Math.abs(D) < 1e-14) return null;
  return [0, 1, 2].map((i) => det(...A.map((r, k) => r.map((x, j) => (j === i ? y[k] : x)))) / D);
}

// ---- Words. A letter is a number 1, 2, …, and its opposite is negative.
export const back = (w) => w.map((x) => -x).reverse();
/** Read a cyclic word from the place i on. */
export const from = (w, i) => [...w.slice(i), ...w.slice(0, i)];
/** Cut from the corner before side i to the corner before side j: two words with the new letter c. */
export function cut(w, i, j, c) {
  if (i > j) [i, j] = [j, i];
  return [[...w.slice(i, j), -c], [c, ...w.slice(j), ...w.slice(0, i)]];
}
/** Glue two polygons along the letter a, which each of them has once. */
export function paste(u, v, a) {
  const i = u.findIndex((x) => Math.abs(x) === a), A = from(u, i).slice(1), s = u[i];
  let w = v, j = w.findIndex((x) => Math.abs(x) === a);
  if (w[j] === s) (w = back(v)), (j = w.findIndex((x) => Math.abs(x) === a));
  return [...A, ...from(w, j).slice(1)];
}
/** Strike out neighbours x, -x as long as something else is left. */
export function strike(w) {
  for (let again = true; again && w.length > 2; ) {
    again = false;
    for (let i = 0; i < w.length; i++) if (w[i] === -w[(i + 1) % w.length]) {
      w = from(w, i).slice(2);
      again = true;
      break;
    }
  }
  return w;
}
/** For each corner the number of its class. Corner i is the one before side i; those with the same number become one point. */
export function classes(w) {
  const n = w.length, up = Array.from({ length: n }, (_, i) => i), root = (i) => (up[i] === i ? i : root(up[i]));
  const tie = (i, j) => (up[root(i % n)] = root(j % n));
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (Math.abs(w[i]) === Math.abs(w[j])) w[i] === w[j] ? (tie(i, j), tie(i + 1, j + 1)) : (tie(i, j + 1), tie(i + 1, j));
  const seen = [];
  return up.map((_, i) => (seen.includes(root(i)) || seen.push(root(i)), seen.indexOf(root(i)) + 1));
}
export const corners = (w) => Math.max(...classes(w));
export const number = (w) => corners(w) - w.length / 2 + 1;
export const twosided = (w) => w.every((x) => w.includes(-x));
export const kind = (w) => (twosided(w) ? [1 - number(w) / 2, "handle"] : [2 - number(w), "twist"]);
/** The first move of the text: a X a Y becomes c c Y X⁻¹, made by one cut and one paste. */
export function twistMove(w, a, c) {
  const v = from(w, w.indexOf(a)), j = v.indexOf(a, 1), [p, q] = cut(v, 1, j + 1, c);
  return paste(q, p, Math.abs(a));
}
/** The second move: a X b Y a⁻¹ Z b⁻¹ T becomes a c a⁻¹ Z Y c⁻¹ X T. */
export function handleMove(w, a, b, c) {
  const v = from(w, w.indexOf(a)), [p, q] = cut(v, 1, v.indexOf(-a), c), r = paste(p, q, Math.abs(b));
  return from(r, r.indexOf(a));
}

// ---- The frame of five equal rods. A = (0, 0), B = (1, 0).
const A = [0, 0], B = [1, 0];
export const arms = (s, t) => ({ C: [B[0] + Math.cos(s), Math.sin(s)], E: [-Math.cos(t), -Math.sin(t)] });
export const F = (s, t) => Math.cos(s) + Math.cos(t) + Math.cos(s - t);
/** The place of D on the side `side` (1 or -1), or null. */
export function top(s, t, side) {
  const { C, E } = arms(s, t), w = [C[0] - E[0], C[1] - E[1]], l = Math.hypot(...w);
  if (l > 2 + 1e-12 || l < 1e-9) return null;
  const h = Math.sqrt(Math.max(0, 1 - (l * l) / 4));
  return [(C[0] + E[0]) / 2 - (side * h * w[1]) / l, (C[1] + E[1]) / 2 + (side * h * w[0]) / l];
}
/** The rim of the hole, as angles [s, t] in all directions from the middle. */
export const rim = Array.from({ length: 121 }, (_, i) => {
  const a = (TAU * i) / 120, c = Math.cos(a), s = Math.sin(a);
  let lo = 0, hi = Math.PI / Math.max(Math.abs(c), Math.abs(s), Math.abs(c - s));
  for (let k = 0; k < 50; k++) { const m = (lo + hi) / 2; F(m * c, m * s) > 0.5 ? (lo = m) : (hi = m); }
  return [lo * c, lo * s];
});

// ---- Names of a note: all x * p / q with whole numbers p, q up to n, or only with powers of 2.
export function names(x, n, octaves) {
  const list = new Set(), all = Array.from({ length: n }, (_, i) => i + 1).filter((k) => !octaves || Number.isInteger(Math.log2(k)));
  for (const p of all) for (const q of all) list.add(p / q);
  return [...list].map((r) => r * x).sort((a, b) => a - b);
}
/** The largest gap on the circle of notes, as a part of an octave. */
export function gap(list) {
  const at = [...new Set(list.map((x) => mod(Math.log2(x)).toFixed(9)))].map(Number).sort((a, b) => a - b);
  return Math.max(...at.map((x, i) => (i ? x - at[i - 1] : x + 1 - at[at.length - 1])));
}
