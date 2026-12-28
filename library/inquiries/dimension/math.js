// The mathematics of the pieces, without a page.
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);

// ---- game: ten wires on six points. A wire is free (0), cut (1) or glued (2).
export const spots = { A: [55, 205], P: [190, 85], Q: [290, 300], R: [420, 55], S: [525, 345], B: [645, 190] };
export const wires = ["AP", "PQ", "QS", "RS", "BR", "AQ", "PR", "PS", "QR", "BS"];
/** Which points hang together by the wires in `use` (a list of numbers): a name for each point. */
export const parts = (use, names = Object.keys(spots), list = wires) => {
  const home = Object.fromEntries(names.map((n) => [n, n]));
  for (const w of use) {
    const [a, b] = [home[list[w][0]], home[list[w][1]]];
    if (a !== b) for (const n of names) if (home[n] === b) home[n] = a;
  }
  return home;
};
const joins = (use) => { const h = parts(use); return h.A === h.B; };
export const over = (state) => {
  if (joins(range(10).filter((w) => state[w] === 2))) return "joined";
  return joins(range(10).filter((w) => state[w] !== 1)) ? null : "apart";
};
const tree = (use) => use.length === 5 && new Set(Object.values(parts(use))).size === 1;
const bits = range(1024).map((m) => range(10).filter((w) => (m >> w) & 1));
const trees = bits.filter(tree);
/** Two trees without cut wires in which exactly the glued wires are common, or null. */
export const twoTrees = (state) => {
  const ok = trees.filter((t) => t.every((w) => state[w] !== 1) && range(10).every((w) => state[w] !== 2 || t.includes(w)));
  for (const s of ok) for (const t of ok) if (s.every((w) => state[w] === 2 || !t.includes(w))) return [s, t];
  return null;
};
const put = (state, w, v) => state.map((x, i) => (i === w ? v : x));
const free = (state) => range(10).filter((w) => state[w] === 0);
/** The answer of the one with the glue. */
export const glue = (state) => {
  const f = free(state), now = f.find((w) => over(put(state, w, 2)) === "joined");
  return now ?? f.find((w) => twoTrees(put(state, w, 2))) ?? f[0];
};
const known = new Map();
/** Does the one with the scissors win, if it is their turn? */
export const cutterWins = (state) => {
  const key = state.join("");
  if (!known.has(key)) known.set(key, free(state).some((w) => { const s = put(state, w, 1); return over(s) === "apart" || (!over(s) && free(s).every((v) => { const u = put(s, v, 2); return !over(u) && cutterWins(u); })); }));
  return known.get(key);
};
/** The move of the machine with the scissors: one that wins, or one that leaves the other few good answers. */
export const cut = (state) => {
  const f = free(state), after = (w) => put(state, w, 1);
  const now = f.find((w) => over(after(w)) === "apart");
  if (now !== undefined) return now;
  const good = (w) => free(after(w)).filter((v) => { const u = put(after(w), v, 2); return over(u) || !cutterWins(u); }).length;
  return f.reduce((best, w) => (good(w) < good(best) ? w : best));
};

// ---- cheap: seven villages
export const villages = { a: [90, 90], b: [330, 55], c: [610, 95], d: [205, 235], e: [455, 220], f: [110, 385], g: [560, 380] };
export const roads = [["ab", 7], ["ad", 5], ["bd", 9], ["bc", 8], ["be", 7], ["ce", 5], ["de", 15], ["df", 6], ["eg", 9], ["fg", 11], ["dg", 12], ["ef", 8]];
export const net = (built) => {
  const home = parts(built, Object.keys(villages), roads.map((r) => r[0])), pieces = new Set(Object.values(home)).size;
  return { price: built.reduce((s, r) => s + roads[r][1], 0), pieces, loops: built.length - (7 - pieces) };
};
export const greedy = () => {
  const order = range(roads.length).sort((x, y) => roads[x][1] - roads[y][1]), got = [];
  for (const r of order) if (net([...got, r]).loops === 0) got.push(r);
  return got;
};

// ---- lines: two lines in each of three planes
export const sixLines = (h) => [[0, 1, h], [0, 1, -h], [h, 0, 1], [-h, 0, 1], [1, h, 0], [1, -h, 0]].map((v) => v.map((x) => x / Math.hypot(1, h)));
const deg = (c) => (Math.acos(Math.min(1, Math.abs(c))) * 180) / Math.PI;
/** The angle in one plane (three times) and the angle between lines of different planes (twelve times). */
export const angles = (h) => [deg((1 - h * h) / (1 + h * h)), deg(h / (1 + h * h))];

// ---- nine: two triples of lines, each given by two points, in a window from -1.5 to 1.5 and -1 to 1
export const A3 = [[[-1.02, -1], [-0.82, 1]], [[-0.1, -1], [0.12, 1]], [[1.12, -1], [0.78, 1]]];
export const B3 = [[[-1.5, -0.78], [1.5, -0.58]], [[-1.5, 0.12], [1.5, -0.06]], [[-1.5, 0.6], [1.5, 0.76]]];
const eq = ([[x, y], [u, v]]) => [y - v, u - x, x * v - u * y];
export const meet = (l, m) => {
  const [a, b, c] = eq(l), [d, e, f] = eq(m), D = a * e - b * d;
  return Math.abs(D) < 1e-9 ? null : [(b * f - c * e) / D, (c * d - a * f) / D];
};
export const nine = A3.flatMap((a) => B3.map((b) => meet(a, b)));
export const terms = (x, y) => [1, x, y, x * x, x * y, y * y, x * x * x, x * x * y, x * y * y, y * y * y];
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
/** Lists of ten numbers of length one, perpendicular to each other, that are zero at the chosen points. */
export const cubics = (chosen) => {
  const rows = [], add = (v, into, e) => {
    let w = [...v];
    for (let k = 0; k < 2; k++) for (const r of [...rows, ...into]) { const c = dot(w, r); w = w.map((x, i) => x - c * r[i]); }
    const n = Math.sqrt(dot(w, w));
    if (n > e) into.push(w.map((x) => x / n));
  };
  for (const [x, y] of chosen) { const t = terms(x, y), n = Math.sqrt(dot(t, t)); add(t.map((v) => v / n), rows.length ? rows : rows, 1e-7); }
  const out = [];
  for (let i = 0; i < 10; i++) add(range(10).map((j) => +(i === j)), out, 1e-6);
  return out;
};
/** Pieces of the curve on which the cubic is zero: for each small square the ends of a straight piece. */
export const contour = (c, m = 90, n = 60) => {
  const at = range(n + 1).map((j) => range(m + 1).map((i) => dot(c, terms(-1.5 + (3 * i) / m, -1 + (2 * j) / n)))), out = [];
  const X = (i) => -1.5 + (3 * i) / m, Y = (j) => -1 + (2 * j) / n;
  for (let j = 0; j < n; j++) for (let i = 0; i < m; i++) {
    const v = [at[j][i], at[j][i + 1], at[j + 1][i + 1], at[j + 1][i]], P = [[X(i), Y(j)], [X(i + 1), Y(j)], [X(i + 1), Y(j + 1)], [X(i), Y(j + 1)]], hit = [];
    for (let k = 0; k < 4; k++) { const a = v[k], b = v[(k + 1) % 4]; if (a > 0 !== b > 0) { const s = a / (a - b); hit.push([0, 1].map((q) => P[k][q] + s * (P[(k + 1) % 4][q] - P[k][q]))); } }
    for (let k = 0; k + 1 < hit.length; k += 2) out.push([hit[k], hit[k + 1]]);
  }
  return out;
};

// ---- hexagon: six points on an ellipse, by their angles
export const E = { x: 350, y: 230, a: 290, b: 185 };
export const onEllipse = (t) => [E.x + E.a * Math.cos(t), E.y - E.b * Math.sin(t)];
export const angleOf = ([x, y]) => Math.atan2((E.y - y) / E.b, (x - E.x) / E.a);
export const startHexagon = [150, 262, 35, 215, 88, 318].map((d) => (d * Math.PI) / 180);
/** The three pairs of opposite sides, and where they meet (null if parallel). */
export const opposite = [[[0, 1], [3, 4]], [[1, 2], [4, 5]], [[2, 3], [5, 0]]];
export const meetings = (ts) => { const p = ts.map(onEllipse); return opposite.map(([s, t]) => meet(s.map((i) => p[i]), t.map((i) => p[i]))); };
/** How far the third point is from the line through the two others, in units of the picture. */
export const off = (m) => {
  const by = [[0, 1, 2], [1, 2, 0], [0, 2, 1]].map(([i, j, k]) => { const [a, b, c] = eq([m[i], m[j]]); return Math.abs(a * m[k][0] + b * m[k][1] + c) / Math.hypot(a, b); });
  return Math.min(...by);
};

// ---- steps: S = (a x + b x² + c x³) / 6, and what it grows by from x to x + 1
export const growth = ([a, b, c]) => [a + b + c, 2 * b + 3 * c, 3 * c];
export const squares = [6, 12, 6];
export const valueOf = ([a, b, c], x) => (a * x + b * x * x + c * x ** 3) / 6;

// ---- cards: the places 0 to 26
export const digits = (k) => [Math.floor(k / 9), Math.floor(k / 3) % 3, k % 3];
export const third = (i, j) => { const a = digits(i), b = digits(j), c = a.map((x, k) => (6 - x - b[k]) % 3); return c[0] * 9 + c[1] * 3 + c[2]; };
/** All lines in a set of places. */
export const linesIn = (set) => {
  const s = [...set].sort((x, y) => x - y), out = [];
  s.forEach((i, k) => s.slice(k + 1).forEach((j) => { const t = third(i, j); if (t > j && set.includes(t)) out.push([i, j, t]); }));
  return out;
};
