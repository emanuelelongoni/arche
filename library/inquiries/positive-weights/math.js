// What the pieces show, without the drawing.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
const det = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]);

// The map of colours: the pure lights from 400 to 700 (CIE 1931, 2 degrees).
export const PURE = [[400, 0.17334, 0.0048], [420, 0.17141, 0.0051], [440, 0.16441, 0.01086], [450, 0.15664, 0.01771], [460, 0.14396, 0.0297], [470, 0.12412, 0.0578], [480, 0.09129, 0.1327], [490, 0.04539, 0.29498], [500, 0.00817, 0.53842], [510, 0.01387, 0.75019], [520, 0.0743, 0.8338], [530, 0.15472, 0.80586], [540, 0.22962, 0.75433], [550, 0.3016, 0.69231], [560, 0.3731, 0.62445], [570, 0.44406, 0.55472], [580, 0.51249, 0.48659], [590, 0.57515, 0.42423], [600, 0.62704, 0.37249], [610, 0.66576, 0.33401], [620, 0.69151, 0.30834], [640, 0.71903, 0.28094], [700, 0.73469, 0.26531]];
export const pure = (n) => PURE.find((p) => p[0] === n).slice(1);
export const SCREEN = [[0.64, 0.33], [0.3, 0.6], [0.15, 0.06]];
export const shares = ([a, b, c], p) => [det(p, b, c), det(a, p, c), det(a, b, p)].map((v) => v / det(a, b, c));
export const area = (ps) => Math.abs(ps.reduce((s, p, i) => { const q = ps[(i + 1) % ps.length]; return s + p[0] * q[1] - q[0] * p[1]; }, 0)) / 2;
const BORDER = PURE.map((p) => p.slice(1));
/** The point itself if it is on the map, otherwise the nearest point of the border. */
export const onMap = (p) => {
  let inside = false, best = null, far = Infinity;
  BORDER.forEach((a, i) => {
    const b = BORDER[(i + 1) % BORDER.length];
    if (a[1] > p[1] !== b[1] > p[1] && p[0] < a[0] + ((b[0] - a[0]) * (p[1] - a[1])) / (b[1] - a[1])) inside = !inside;
    const d = [b[0] - a[0], b[1] - a[1]], t = Math.max(0, Math.min(1, ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2))), q = [a[0] + t * d[0], a[1] + t * d[1]], e = Math.hypot(q[0] - p[0], q[1] - p[1]);
    if (e < far) (far = e), (best = q);
  });
  return inside ? p : best;
};
/** What a screen shows at this place of the map, as bright as it can. */
export const colour = ([x, y]) => {
  const X = x / y, Z = (1 - x - y) / y, rgb = [3.2406 * X - 1.5372 - 0.4986 * Z, -0.9689 * X + 1.8758 + 0.0415 * Z, 0.0557 * X - 0.204 + 1.057 * Z].map((v) => Math.max(v, 0)), m = Math.max(...rgb);
  return `rgb(${rgb.map((v) => Math.round(255 * (v / m) ** (1 / 2.2))).join(" ")})`;
};

// Three weights on a curve that is bent upwards.
export const bent = (x) => 0.4 + ((x - 1) * (x - 1)) / 9;
export const PINS = [1, 4, 7];
export const centre = (w) => { const s = w.reduce((a, b) => a + b); return [PINS.reduce((a, x, i) => a + w[i] * x, 0) / s, PINS.reduce((a, x, i) => a + w[i] * bent(x), 0) / s]; };

// Curves from points: saw the corners off, or keep the points and insert new ones.
const mix = (ps, w) => [0, 1].map((c) => ps.reduce((s, p, i) => s + w[i] * p[c], 0));
export const saw = (ps) => [ps[0], ...ps.slice(1, -1).flatMap((b, i) => [mix([ps[i], b], [0.25, 0.75]), mix([b, ps[i + 2]], [0.75, 0.25])]), ps.at(-1)];
export const through = (ps) => ps.flatMap((b, i) => {
  if (i === ps.length - 1) return [b];
  const c = ps[i + 1], a = ps[i - 1] ?? mix([b, c], [2, -1]), d = ps[i + 2] ?? mix([c, b], [2, -1]);
  return [b, mix([a, b, c, d], [-1 / 16, 9 / 16, 9 / 16, -1 / 16])];
});
export const changes = (list) => list.filter((v) => Math.abs(v) > 1e-9).reduce((n, v, i, a) => n + (i && v > 0 !== a[i - 1] > 0 ? 1 : 0), 0);

// Nets of triangles in a polygon with eight corners.
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const OUTER = 8;
export const net = (seed, inner = 9) => {
  const r = dice(seed), P = range(OUTER).map((i) => [Math.cos(((i + 0.5) * Math.PI) / 4), Math.sin(((i + 0.5) * Math.PI) / 4)]);
  while (P.length < OUTER + inner) { const q = [1.7 * r() - 0.85, 1.7 * r() - 0.85]; if (Math.hypot(...q) < 0.8 && P.every((p) => Math.hypot(p[0] - q[0], p[1] - q[1]) > 0.27)) P.push(q); }
  const T = [], n = P.length;
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) for (let c = b + 1; c < n; c++) {
    const [i, j, k] = det(P[a], P[b], P[c]) > 0 ? [a, b, c] : [a, c, b], [A, B, C] = [P[i], P[j], P[k]];
    const empty = P.every((q, m) => {
      if (m === a || m === b || m === c) return true;
      const [u, v, w] = [A, B, C].map((s) => [s[0] - q[0], s[1] - q[1], (s[0] - q[0]) ** 2 + (s[1] - q[1]) ** 2]);
      return u[0] * (v[1] * w[2] - w[1] * v[2]) - u[1] * (v[0] * w[2] - w[0] * v[2]) + u[2] * (v[0] * w[1] - w[0] * v[1]) < 0;
    });
    if (empty) T.push([i, j, k]);
  }
  const E = [...new Set(T.flatMap(([a, b, c]) => [[a, b], [b, c], [a, c]].map((e) => e.sort((x, y) => x - y).join())))].map((s) => s.split(",").map(Number));
  return { P, T, E };
};
/** The state of rest, for the strengths s of the threads. */
export const rest = ({ P, E }, s = E.map(() => 1)) => {
  const n = P.length - OUTER, M = range(n).map((i) => range(n + 2).map(() => 0)), at = (v) => v - OUTER;
  E.forEach(([a, b], e) => [[a, b], [b, a]].forEach(([v, u]) => {
    if (v < OUTER) return;
    M[at(v)][at(v)] += s[e];
    if (u < OUTER) (M[at(v)][n] += s[e] * P[u][0]), (M[at(v)][n + 1] += s[e] * P[u][1]);
    else M[at(v)][at(u)] -= s[e];
  }));
  for (let c = 0; c < n; c++) {
    const p = range(n - c, c).reduce((m, r) => (Math.abs(M[r][c]) > Math.abs(M[m][c]) ? r : m), c);
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k < n + 2; k++) M[r][k] -= f * M[c][k]; }
  }
  return [...P.slice(0, OUTER), ...M.map((row, i) => [row[n] / row[i], row[n + 1] / row[i]])];
};
/** One step: every free knot goes to the mean of its neighbours. */
export const step = ({ E }, pos) => pos.map((p, v) => { if (v < OUTER) return p; const near = E.filter((e) => e.includes(v)).map(([a, b]) => pos[a === v ? b : a]); return mix(near, near.map(() => 1 / near.length)); });
export const tangle = (r, n) => range(n).map(() => { const a = 2 * Math.PI * r(), d = 0.85 * Math.sqrt(r()); return [d * Math.cos(a), d * Math.sin(a)]; });
export const crossings = ({ E }, pos) => {
  const bad = new Set(); let n = 0;
  E.forEach(([a, b], i) => E.slice(0, i).forEach(([c, d], j) => {
    if (a === c || a === d || b === c || b === d) return;
    const [A, B, C, D] = [a, b, c, d].map((v) => pos[v]);
    if (det(A, B, C) > 0 !== det(A, B, D) > 0 && det(C, D, A) > 0 !== det(C, D, B) > 0) bad.add(i), bad.add(j), n++;
  }));
  return { n, bad };
};

// All averages of n choices from a set of points on squared paper, as sums.
export const SETS = { three: [[0, 0], [4, 1], [1, 4]], ring: [[0, 4], [0, 2], [1, 0], [3, 0], [4, 2]], two: [[0, 0], [1, 0], [4, 4], [3, 4]] };
export const sums = (A, n) => {
  let S = [[0, 0]];
  for (let i = 0; i < n; i++) S = [...new Map(S.flatMap((s) => A.map((a) => [s[0] + a[0], s[1] + a[1]])).map((p) => [p.join(), p])).values()];
  return S;
};

// Twenty-five people and twenty groups: rows, columns, and the slanting lines in both directions.
export const GROUPS = range(5).flatMap((i) => [(j) => [i, j], (j) => [j, i], (j) => [j, (i + j) % 5], (j) => [j, (i - j + 5) % 5]].map((f) => range(5).map((j) => { const [r, c] = f(j); return 5 * r + c; })));
export const gap = (team, g) => Math.abs(g.reduce((s, p) => s + (team[p] ? 1 : -1), 0));
