// The mathematics of the pieces: graphs as { n, lines: [[u, v], ...] }, colours and labels as plain numbers.

export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const neighbours = ({ n, lines }) => {
  const near = range(n).map(() => new Set());
  for (const [u, v] of lines) near[u].add(v), near[v].add(u);
  return near;
};
/** A colouring with the colours 1, ..., q, or null. */
export function colouring(graph, q) {
  const near = neighbours(graph), c = Array(graph.n).fill(0);
  const go = () => {
    // the point with the fewest free colours comes first
    let best = -1, free;
    for (let v = 0; v < graph.n; v++) {
      if (c[v]) continue;
      const taken = new Set([...near[v]].map((w) => c[w])), open = range(q).map((i) => i + 1).filter((i) => !taken.has(i));
      if (best < 0 || open.length < free.length) (best = v), (free = open);
    }
    if (best < 0) return true;
    const most = Math.max(...c);
    for (const i of free) {
      if (i > most + 1) break;
      c[best] = i;
      if (go()) return true;
    }
    c[best] = 0;
    return false;
  };
  return go() ? c : null;
}
export const needs = (graph) => range(graph.n + 1).find((q) => colouring(graph, q));
export const wrong = ({ lines }, c) => lines.filter(([u, v]) => c[u] && c[u] === c[v]);

// Nineteen coins: seven tips p0, ..., p6 (the points 0 to 6), and between the tips i - 1 and i the coins 5 + 2i and 6 + 2i.
export function coins() {
  const s = Math.sqrt, half = [[-1 / 2, 0], [-3 / 2, s(2)], [-3 / 2, s(2) + s(3)]], flip = ([x, y]) => [-x, y];
  const tips = [...half, [0, s(2) + 1.5 * s(3)], ...half.map(flip).reverse()], at = [...tips];
  for (let i = 1; i < 7; i++) {
    const [a, b] = [tips[i - 1], tips[i]], m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], d = [(b[0] - a[0]) / s(3) / 2, (b[1] - a[1]) / s(3) / 2];
    at.push([m[0] - d[1], m[1] + d[0]], [m[0] + d[1], m[1] - d[0]]);
  }
  const lines = [];
  for (let i = 0; i < 19; i++) for (let j = 0; j < i; j++) if (Math.hypot(at[i][0] - at[j][0], at[i][1] - at[j][1]) < 1 + 1e-9) lines.push([j, i]);
  return { n: 19, at, lines };
}

/** A longest drive along the arrows that passes no point twice. */
export function longest({ n, lines }) {
  const out = range(n).map(() => []);
  for (const [u, v] of lines) out[u].push(v);
  let best = [];
  const way = [], used = Array(n).fill(false);
  const go = (v) => {
    used[v] = true;
    way.push(v);
    if (way.length > best.length) best = [...way];
    for (const w of out[v]) if (best.length < n && !used[w]) go(w);
    way.pop();
    used[v] = false;
  };
  for (let v = 0; v < n; v++) go(v);
  return best;
}
const ring = (n, r, turn = 0) => range(n).map((i) => [Math.sin((2 * Math.PI * i) / n + turn) * r, -Math.cos((2 * Math.PI * i) / n + turn) * r]);
const net = () => {
  const at = [], lines = [], name = (r, i) => (r * (r + 1)) / 2 + i;
  for (let r = 0; r < 4; r++) for (let i = 0; i <= r; i++) {
    at.push([(i - r / 2) * 64, (r - 2) * 55]);
    if (r < 3) lines.push([name(r, i), name(r + 1, i)], [name(r + 1, i + 1), name(r, i)], [name(r + 1, i), name(r + 1, i + 1)]);
  }
  return { n: 10, at, lines };
};
export const towns = {
  four: { n: 4, at: [[0, 14], ...ring(3, 100).map(([x, y]) => [x, y + 14])], lines: [[0, 1], [2, 0], [0, 3], [1, 2], [2, 3], [3, 1]] },
  net: net(),
  wheel: { n: 6, at: [[0, 6], ...ring(5, 104).map(([x, y]) => [x, y + 6])], lines: [[0, 1], [2, 0], [0, 3], [4, 0], [0, 5], [1, 2], [2, 3], [3, 4], [4, 5], [5, 1]] },
};

// Fourteen: the heights h0, ..., h3 round a square. The four differences are the products with the corners of a tetrahedron.
const tips = [[Math.sqrt(2 / 3), 0, Math.sqrt(1 / 3)], [0, Math.sqrt(2 / 3), -Math.sqrt(1 / 3)], [-Math.sqrt(2 / 3), 0, Math.sqrt(1 / 3)], [0, -Math.sqrt(2 / 3), -Math.sqrt(1 / 3)]];
/** From a place in the flat picture to the four differences h1 - h0, h2 - h1, h3 - h2, h0 - h3. */
export const differences = ([x, y]) => {
  const r = x * x + y * y, p = [(2 * x) / (r + 1), (2 * y) / (r + 1), (r - 1) / (r + 1)];
  return tips.map((t) => t[0] * p[0] + t[1] * p[1] + t[2] * p[2]);
};
/** The circles on which one difference is zero: [x, y, radius]. */
export const circles = tips.map(([a, b, c]) => [-a / c, -b / c, Math.sqrt(3)]);
export const heights = (place) => {
  const d = differences(place), h = [0, d[0], d[0] + d[1], d[0] + d[1] + d[2]], low = Math.min(...h);
  return h.map((v) => v - low);
};

// Tickets between the stations 0, ..., n - 1, as "i,j" with i < j.
export const digit = (i, j, places = 4) => range(places).find((p) => ((i ^ j) >> (places - 1 - p)) & 1) + 1;
export const clashes = (n, colour) => {
  const bad = [];
  for (let j = 0; j < n; j++) for (let i = 0; i < j; i++) for (let k = j + 1; k < n; k++) if (colour(i, j) && colour(i, j) === colour(j, k)) bad.push([i, j, k]);
  return bad;
};

/** A closed walk of odd length, at most `most`, among the rising rows of k stations out of n, by chance. */
export function oddWalk(k, n, most, dice = Math.random) {
  const pick = (list) => list[Math.floor(dice() * list.length)], memory = new Map();
  const next = (row) => {
    const key = row.join();
    if (!memory.has(key)) memory.set(key, [...range(n).filter((x) => x > row[k - 1]).map((x) => [...row.slice(1), x]), ...range(n).filter((x) => x < row[0]).map((x) => [x, ...row.slice(0, -1)])]);
    return memory.get(key);
  };
  for (;;) {
    let start = [];
    while (start.length < k) start = [...new Set([...start, Math.floor(dice() * n)])].sort((a, b) => a - b);
    // away[t] holds the rows from which t steps can lead back to the start
    const away = [new Map([[start.join(), start]])];
    for (let t = 1; t <= most; t++) away.push(new Map([...away[t - 1].values()].flatMap(next).map((r) => [r.join(), r])));
    const lengths = range(most + 1).filter((t) => t % 2 && away[t].has(start.join()));
    if (!lengths.length) continue;
    const L = pick(lengths), walk = [start];
    while (walk.length < L) walk.push(pick(next(walk.at(-1)).filter((r) => away[L - walk.length].has(r.join()))));
    return walk;
  }
}
/** The steps of a closed walk: +1 with the arrow, -1 against it. */
export const senses = (walk) => walk.map((w, i) => {
  const v = walk[(i + 1) % walk.length];
  return w.length > 1 ? (w.slice(1).join() === v.slice(0, -1).join() ? 1 : -1) : v[0] > w[0] ? 1 : -1;
});
export const turns = (walk) => senses(walk).map((s, i, all) => s !== all[(i + all.length - 1) % all.length]);
/** One level lower: what neighbours have in common, with the repetitions at the turns struck out. */
export const strike = (walk) => {
  const s = senses(walk), t = turns(walk);
  // the common part of a point and the next one
  const common = walk.map((w, i) => (s[i] > 0 ? w.slice(1) : w.slice(0, -1)));
  return common.filter((_, i) => !t[i]);
};

// Words with the letters 1, -1, 0
export const words = (n) => range(3 ** n).map((m) => range(n).map((i) => (Math.floor(m / 3 ** i) % 3) - 1)).filter((w) => w.some((x) => x));
export const grows = (v, w) => v.join() !== w.join() && v.every((x, i) => !x || x === w[i]);
export const opposite = (w) => w.map((x) => -x || 0);
export function ladders(n, all = words(n)) {
  const by = range(n + 1).map((s) => all.filter((w) => w.filter((x) => x).length === s));
  let rows = by[1].map((w) => [w]);
  for (let s = 2; s <= n; s++) rows = rows.flatMap((r) => by[s].filter((w) => grows(r.at(-1), w)).map((w) => [...r, w]));
  return rows;
}
/** 0 if the labels are not mixed, otherwise the sign of the smallest one. */
export const mixed = (labels) => {
  const row = [...labels].sort((a, b) => Math.abs(a) - Math.abs(b));
  return row.every((x, i) => !i || (Math.abs(x) > Math.abs(row[i - 1]) && x * row[i - 1] < 0)) ? Math.sign(row[0]) : 0;
};

// Building: the rules for q = 3. A graph here also has places.
export const block = () => ({ n: 4, at: [[0, -110], [-95, 55], [0, 0], [95, 55]], lines: [[0, 1], [0, 2], [0, 3], [1, 2], [2, 3], [1, 3]] });
/** Couple with a new block at the line number k. */
export function couple({ n, at, lines }, k, side = 1) {
  const [x, y] = lines[k], [a, b] = [at[x], at[y]], d = [b[0] - a[0], b[1] - a[1]];
  const put = (s, t) => [a[0] + s * d[0] - side * t * d[1], a[1] + s * d[1] + side * t * d[0]];
  return {
    n: n + 3,
    at: [...at, put(0.3, 0.27), put(0.42, -0.2), put(0.68, 0.07)],
    lines: [...lines.filter((_, i) => i !== k), [x, n], [x, n + 1], [n, n + 1], [n, n + 2], [n + 1, n + 2], [n + 2, y]],
  };
}
export const joined = ({ lines }, u, v) => lines.some(([a, b]) => (a === u && b === v) || (a === v && b === u));
export function unite(graph, u, v) {
  if (u === v || joined(graph, u, v)) return graph;
  const [a, b] = [Math.min(u, v), Math.max(u, v)], to = (x) => (x === b ? a : x > b ? x - 1 : x), seen = new Set();
  const at = graph.at.map((p, i) => (i === a ? [(p[0] + graph.at[b][0]) / 2, (p[1] + graph.at[b][1]) / 2] : p)).filter((_, i) => i !== b);
  const lines = graph.lines.map(([x, y]) => [to(x), to(y)]).filter(([x, y]) => {
    const key = [x, y].sort((s, t) => s - t).join();
    return !seen.has(key) && seen.add(key);
  });
  return { n: graph.n - 1, at, lines };
}
/** Is it the wheel with five spokes? */
export const isWheel = (graph) => {
  if (graph.n !== 6 || graph.lines.length !== 10) return false;
  const size = neighbours(graph).map((s) => s.size).sort();
  return size.join() === "3,3,3,3,3,5";
};
/** Move the points apart a little, so that one can see the lines. */
export function relax({ n, at, lines }, rounds = 60) {
  let p = at.map((q, i) => [q[0] + Math.sin(i * 7) * 2, q[1] + Math.cos(i * 5) * 2]);
  const rest = 330 / Math.sqrt(n + 2);
  for (let t = 0; t < rounds; t++) {
    const f = p.map(([x, y]) => [-x * 0.02, -y * 0.03]);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      if (i === j) continue;
      const d = [p[i][0] - p[j][0], p[i][1] - p[j][1]], r = Math.hypot(...d) + 0.01, k = (0.12 * rest * rest) / (r * r);
      f[i][0] += d[0] * k, f[i][1] += d[1] * k;
    }
    for (const [i, j] of lines) {
      const d = [p[i][0] - p[j][0], p[i][1] - p[j][1]], r = Math.hypot(...d) + 0.01, k = (0.12 * r) / rest;
      f[i][0] -= d[0] * k, f[i][1] -= d[1] * k, f[j][0] += d[0] * k, f[j][1] += d[1] * k;
    }
    p = p.map(([x, y], i) => [x + Math.max(-9, Math.min(9, f[i][0])), y + Math.max(-9, Math.min(9, f[i][1]))]);
  }
  const mid = [0, 1].map((c) => (Math.max(...p.map((q) => q[c])) + Math.min(...p.map((q) => q[c]))) / 2);
  const zoom = Math.min(1.6, 178 / Math.max(1, ...p.map((q) => Math.abs(q[0] - mid[0]))), 138 / Math.max(1, ...p.map((q) => Math.abs(q[1] - mid[1]))));
  return { n, lines, at: p.map((q) => [(q[0] - mid[0]) * zoom, (q[1] - mid[1]) * zoom]) };
}
