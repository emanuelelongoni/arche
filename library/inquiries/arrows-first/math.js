// The mathematics of the pieces, without a page. A net is { n, lines: [[a, b], …] } with the points 0 … n − 1. A pair [a, a] is a point joined to itself.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const table = ({ n, lines }) => {
  const t = range(n).map(() => Array(n).fill(false));
  for (const [a, b] of lines) t[a][b] = t[b][a] = true;
  return t;
};
/** All maps from T to G, as lists of points of G. With `apart` only those that send different points to different points. */
export const maps = (T, G, apart = false) => {
  const t = table(T), g = table(G), out = [], at = [];
  const go = (i) => {
    if (i === T.n) return void out.push([...at]);
    for (let v = 0; v < G.n; v++) {
      if (apart && at.includes(v)) continue;
      if (t[i][i] && !g[v][v]) continue;
      if (at.some((w, j) => t[i][j] && !g[w][v])) continue;
      at.push(v);
      go(i + 1);
      at.pop();
    }
  };
  go(0);
  return out;
};
export const count = (T, G, apart) => maps(T, G, apart).length;
export const orders = (n) => (n === 0 ? [[]] : orders(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])));
export const same = (G, H) => G.n === H.n && G.lines.length === H.lines.length && count(G, H, true) > 0;

export const ring = (n) => ({ n, lines: range(n).map((i) => [i, (i + 1) % n]) });
export const path = (n) => ({ n, lines: range(n - 1).map((i) => [i, i + 1]) });
export const star = (k) => ({ n: k + 1, lines: range(k).map((i) => [0, i + 1]) });
export const beside = (G, H) => ({ n: G.n + H.n, lines: [...G.lines, ...H.lines.map(([a, b]) => [a + G.n, b + G.n])] });
export const without = (G, v) => ({ n: G.n - 1, lines: G.lines.filter((l) => !l.includes(v)).map((l) => l.map((x) => x - (x > v))) });
/** The product: points are the pairs (g, h), written g·|H| + h. */
export const product = (G, H) => {
  const g = table(G), h = table(H), lines = [], n = G.n * H.n, at = (k) => [Math.floor(k / H.n), k % H.n];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (g[at(a)[0]][at(b)[0]] && h[at(a)[1]][at(b)[1]]) lines.push([a, b]);
  return { n, lines };
};
/** All nets with n points, one of each kind. */
export const kinds = (n) => {
  const pairs = range(n).flatMap((a) => range(a).map((b) => [b, a])), out = [];
  for (let s = 0; s < 2 ** pairs.length; s++) {
    const G = { n, lines: pairs.filter((_, i) => (s >> i) & 1) };
    if (!out.some((H) => same(G, H))) out.push(G);
  }
  return out.sort((a, b) => a.lines.length - b.lines.length);
};

// what is in the box
export const tests = { point: path(1), line: path(2), hook: path(3), star: star(3), triangle: ring(3), square: ring(4) };

// groupings
/** The net whose points are the groups. `g[i]` is the group of the point i. */
export const grouped = (T, g) => {
  const names = [...new Set(g)], lines = new Map();
  for (const [a, b] of T.lines) {
    const p = [names.indexOf(g[a]), names.indexOf(g[b])].sort((x, y) => x - y);
    lines.set(p.join(), p);
  }
  return { n: names.length, lines: [...lines.values()] };
};
/** The number of the group, counted by the first appearance: a normal form. */
export const tidy = (g) => {
  const names = [...new Set(g)];
  return g.map((x) => names.indexOf(x));
};
export const groupings = (n) => {
  let out = [[]];
  for (let i = 0; i < n; i++) out = out.flatMap((g) => range(Math.max(-1, ...g) + 2).map((k) => [...g, k]));
  return out;
};
/** Groupings that put no two joined points together. */
export const loose = (T) => groupings(T.n).filter((g) => T.lines.every(([a, b]) => g[a] !== g[b]));

// the pieces of a net
export const parts = (G) => {
  const at = range(G.n);
  for (const [a, b] of G.lines) {
    const [x, y] = [at[a], at[b]];
    at.forEach((z, i) => z === y && (at[i] = x));
  }
  return at;
};
/** The points that hang together with v, in the order of a walk round the ring. Every point has two neighbours. */
export const round = (G, v) => {
  const t = table(G), out = [v];
  for (;;) {
    const next = range(G.n).find((w) => t[out.at(-1)][w] && !out.includes(w));
    if (next == null) return out;
    out.push(next);
  }
};

// questions that somebody may answer
const subsets = (n) => range(2 ** n).map((s) => range(n).map((i) => (s >> i) & 1));
const colourings = (n, k) => range(k ** n).map((s) => range(n).map((i) => Math.floor(s / k ** i) % k));
export const questions = {
  three: { name: "Three colours", says: "colour the points with three colours, joined points differently", f: (T) => colourings(T.n, 3).filter((c) => T.lines.every(([a, b]) => c[a] !== c[b])).length },
  apart: { name: "No two joined", says: "choose some points, or none, so that no two chosen ones are joined", f: (T) => subsets(T.n).filter((c) => T.lines.every(([a, b]) => !(c[a] && c[b]))).length },
  closed: { name: "No line leaves", says: "choose some points, or none, so that no line joins a chosen point to one that is not chosen", f: (T) => subsets(T.n).filter((c) => T.lines.every(([a, b]) => c[a] === c[b])).length },
  steps: { name: "Steps of one", says: "write 1, 2, 3 or 4 at each point, so that the numbers at joined points differ by exactly 1", f: (T) => colourings(T.n, 4).filter((c) => T.lines.every(([a, b]) => Math.abs(c[a] - c[b]) === 1)).length },
  fire: { name: "Fire and ice", says: "make each point hot, warm or cold, so that no hot point is joined to a cold one", f: (T) => colourings(T.n, 3).filter((c) => T.lines.every(([a, b]) => Math.abs(c[a] - c[b]) < 2)).length },
  all: { name: "All three used", says: "colour the points with three colours, joined points differently, and use each colour at least once", f: (T) => colourings(T.n, 3).filter((c) => new Set(c).size === 3 && T.lines.every(([a, b]) => c[a] !== c[b])).length },
};
export const asked = { point: path(1), two: { n: 2, lines: [] }, line: path(2), hook: path(3), triangle: ring(3), square: ring(4) };

// the three translators: from walks a, b, c in G to walks in H
export const from = { n: 4, lines: [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2]] };
export const into = { n: 5, lines: [[0, 1], [1, 2], [2, 0], [2, 3], [3, 4], [4, 2]] };
const f = [2, 0, 1, 0], g = [2, 4, 3, 4];
export const translators = {
  first: (x) => (x.length === 3 ? [...x].reverse() : x).map((v) => f[v]),
  second: (x) => (x.length === 3 && x[0] === x[2] && x[1] === 0 ? x.map((v, i) => (i === 2 ? g : f)[v]) : x.map((v) => f[v])),
  third: (x) => x.map((v) => g[v]),
};

// worlds: remainders on division by m, alone or with ε, where ε² = 0. A number is [a, b] for a + bε.
const mod = (x, m) => ((x % m) + m) % m;
export const world = (m, eps) => ({ m, eps, size: eps ? m * m : m, all: range(m).flatMap((a) => (eps ? range(m).map((b) => [a, b]) : [[a, 0]])) });
const times = ([a, b], [c, d], m) => [mod(a * c, m), mod(a * d + b * c, m)];
/** The value of a polynomial, given by its coefficients from the constant one on. */
export const value = (p, x, m) => p.reduceRight((s, c) => { const [a, b] = times(s, x, m); return [mod(a + c, m), b]; }, [0, 0]);
export const solutions = (list, w) => w.all.filter((x) => list.every((p) => value(p, x, w.m).every((c) => c === 0)));
export const pairs = [
  { says: ["$x = 0$", "$x^2 = 0$"], of: [[[0, 1]], [[0, 0, 1]]] },
  { says: ["$x^2 = x$", "$x^3 = x^2$"], of: [[[0, -1, 1]], [[0, 0, -1, 1]]] },
  { says: ["$x^2 = 1$", "$x^4 = 1$"], of: [[[-1, 0, 1]], [[-1, 0, 0, 0, 1]]] },
  { says: ["$2 = 0$", "$2 = 0$ and $x^2 = x$"], of: [[[2]], [[2], [0, -1, 1]]] },
  { says: ["$x^2 + x = 2$", "$(x-1)(x+2) = 0$"], of: [[[-2, 1, 1]], [[-2, 1, 1]]] },
];

// rounds of colours
/** One more round for several nets at once: the new colour is the old one together with the colours of the neighbours. */
export const finer = (nets, colours) => {
  const keys = nets.map((G, k) => { const t = table(G); return range(G.n).map((v) => `${colours[k][v]}:${range(G.n).filter((w) => t[v][w]).map((w) => colours[k][w]).sort((a, b) => a - b)}`); });
  const names = [...new Set(keys.flat())].sort();
  return keys.map((l) => l.map((k) => names.indexOf(k)));
};
export const alike = ([a, b]) => String([...a].sort((x, y) => x - y)) === String([...b].sort((x, y) => x - y));
