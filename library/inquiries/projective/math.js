// What the pieces show, without the drawing.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);

// The sieve: the line through (-a, a²) and (b, b²) at the place x.
export const height = (a, b, x) => a * a + (b - a) * (x + a);
export const prime = (n) => n > 1 && range(n).every((d) => d < 2 || n % d);

// The sheet for x² + px + q = 0: p at (0, p), q at (1, q), and x on the curve.
export const onCurve = (x) => [1 / (1 + x), (-x * x) / (1 + x)];
export const solutions = (p, q) => {
  const d = p * p - 4 * q;
  if (d < -1e-9) return [];
  const r = Math.sqrt(Math.max(d, 0));
  return [...new Set([(-p - r) / 2, (-p + r) / 2])].filter((x) => x > 1e-9);
};

// People on a beach: [place, distance, height]. The camera is at the height EYE; the film is upright.
export const EYE = 1.6;
export const scenes = [
  [[-3.1, 8, 1.62], [0.35, 4.6, 1.5], [5, 14, 1.86]],
  [[-1.35, 5, 1.74], [1.6, 11, 1.78], [2.3, 6.2, 1.52]],
  [[-5.6, 16, 1.7], [-0.3, 7.5, 1.58], [1.75, 4.8, 1.66]],
];
export const seen = ([x, d, h]) => ({ x: x / d, foot: EYE / d, top: (EYE - h) / d });
export const tallest = (scene) => scene.reduce((b, p, i) => (p[2] > scene[b][2] ? i : b), 0);

// A change of the picture that keeps lines, leaves the axis y = 0 alone and brings the horizon down to the height 1/k.
export const bring = (k) => ([x, y]) => [x / (1 + k * y), y / (1 + k * y)];
/** The points of the two constructions, before the change. */
export const construct = {
  sum: (a, b) => ({ U: [0, 1], V: [b, 1], end: [a + b, 0] }),
  product: (a, b) => ({ U: [0, 1], R: [0, b], end: [a * b, 0] }),
};

// The figure of nine points: O = (0,0), P = (1,0), Q = (0,1), T = (t,1), S = (1,s) with PT parallel to OS.
export const figure = (t) => {
  const s = 1 / (t - 1);
  return { s, angle: (Math.atan(s - 1) - Math.atan(1 / t)) * (180 / Math.PI) };
};

// Lines as [a, b, c] with ax + by + c = 0.
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const cross = (u, v) => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
const dot = (u, v) => u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
const SEEDS = { 4: 15080, 5: 1784, 6: 8869, 7: 13805 };
// The planes at right angles to the six axes of the solid with twenty triangles.
const G = (1 + Math.sqrt(5)) / 2, AXES = [[0, 1, G], [0, 1, -G], [1, G, 0], [1, -G, 0], [G, 0, 1], [-G, 0, 1]];
export const SPECIAL = 0;
const turned = (u, v) => ([x, y, z]) => { const a = x * Math.cos(u) - y * Math.sin(u), b = x * Math.sin(u) + y * Math.cos(u); return [a, b * Math.cos(v) - z * Math.sin(v), b * Math.sin(v) + z * Math.cos(v)]; };
export const drawing = (n) => {
  if (n === SPECIAL) return AXES.map(turned(2.02, 0.78));
  const r = dice(SEEDS[n]);
  return range(n).map((i) => {
    const a = ((i + 0.25 + 0.5 * r()) * Math.PI) / n, d = 1.6 * r() - 0.8;
    return [Math.cos(a), Math.sin(a), -d];
  });
};
/** The same lines after the line k (or none, k = -1) has been sent to infinity, moved and stretched so that the crossings fill the picture. Each with its number. */
export const sent = (lines, k) => {
  const away = k < 0 ? [0, 0, 1] : lines[k], near = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].sort((u, v) => Math.abs(dot(u, away)) - Math.abs(dot(v, away)));
  const rest = lines.map((l, i) => [i, l]).filter(([i]) => i !== k);
  const pts = rest.flatMap(([i, l], a) => rest.slice(a + 1).map(([j, m]) => { const p = cross(l, m), w = dot(away, p); return { i, j, at: [dot(near[0], p) / w, dot(near[1], p) / w] }; }));
  // move the middle to 0 and make the spread the same in all directions
  const mean = [0, 1].map((c) => pts.reduce((s, p) => s + p.at[c], 0) / pts.length);
  const cov = (c, d) => pts.reduce((s, p) => s + (p.at[c] - mean[c]) * (p.at[d] - mean[d]), 0) / pts.length;
  const a = Math.sqrt(cov(0, 0)), b = cov(0, 1) / a, d = Math.sqrt(cov(1, 1) - b * b);
  for (const p of pts) { const x = (p.at[0] - mean[0]) / a; p.at = [x, (p.at[1] - mean[1] - b * x) / d]; }
  return { pts, names: rest.map(([i]) => i) };
};
/** The bounded triangles, and the angles that are triangles with a side at infinity: a corner and the two directions that lead away. */
export const fields = ({ pts, names }) => {
  const of = (i, j) => pts.find((p) => (p.i === i && p.j === j) || (p.i === j && p.j === i)).at, on = (i) => pts.filter((p) => p.i === i || p.j === i).map((p) => p.at);
  const line = (i) => { const [p, q] = on(i); return cross([...p, 1], [...q, 1]); };
  const triangles = [], angles = [];
  names.forEach((i, a) => names.slice(a + 1).forEach((j, b) => {
    const P = of(i, j), ways = [i, j].map((l) => { const v = on(l).filter((q) => q !== P).map((q) => [q[0] - P[0], q[1] - P[1]]), u = v[0]; return v.every((w) => w[0] * u[0] + w[1] * u[1] > 0) ? [-u[0], -u[1]] : null; });
    if (ways[0] && ways[1]) angles.push({ i, j, at: P, ways });
    names.slice(a + b + 2).forEach((k) => {
      const T = [P, of(j, k), of(i, k)];
      if (names.every((m) => [i, j, k].includes(m) || new Set(T.map((q) => Math.sign(dot(line(m), [...q, 1])))).size === 1)) triangles.push(T);
    });
  }));
  return { triangles, angles };
};
