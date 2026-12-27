// The mathematics behind the pieces, without a page, so that check.mjs can test it.

// ---- Even and odd: a set is a BigInt, one bit for each edge.
export const set = (list) => list.reduce((s, i) => s ^ (1n << BigInt(i)), 0n);
const top = (x) => x.toString(2).length - 1;
/** Elimination. `add(x)` says whether x is new, and `solve(x)` gives the rows whose sum is x, or null. */
export function rows() {
  const lead = new Map();
  let n = 0;
  const reduce = (x, by = 0n) => {
    while (x) {
      const r = lead.get(top(x));
      if (!r) break;
      (x ^= r[0]), (by ^= r[1]);
    }
    return [x, by];
  };
  return {
    add(x) {
      const [y, by] = reduce(x, 1n << BigInt(n++));
      if (y) lead.set(top(y), [y, by]);
      return !!y;
    },
    solve(x) {
      const [y, by] = reduce(x);
      return y ? null : Array.from({ length: n }, (_, i) => i).filter((i) => (by >> BigInt(i)) & 1n);
    },
    get size() {
      return lead.size;
    },
  };
}
/** The account of a net: edges as pairs of corners, faces as lists of edges. */
export function account(V, edges, faces) {
  const up = Array.from({ length: V }, (_, i) => i), root = (i) => (up[i] === i ? i : (up[i] = root(up[i])));
  let p = V;
  for (const [a, b] of edges) if (root(a) !== root(b)) (up[root(a)] = root(b)), p--;
  const R = rows();
  for (const f of faces) R.add(set(f));
  return { p, h: edges.length - V + p - R.size, c: faces.length - R.size };
}

// ---- The sheet of squares with holes. Edges are "h x y" (from x, y to the right) and "v x y" (down).
export const sheet = { w: 9, h: 6, holes: ["2 2", "6 3"] };
export const rimOf = (x, y) => [`h ${x} ${y}`, `h ${x} ${y + 1}`, `v ${x} ${y}`, `v ${x + 1} ${y}`];
export const add = (thread, more) => {
  const s = new Set(thread);
  for (const e of more) s.has(e) ? s.delete(e) : s.add(e);
  return s;
};
/** The rim of a rectangle of squares, x0 <= x < x1. */
export const loop = (x0, y0, x1, y1) => {
  let s = new Set();
  for (let x = x0; x < x1; x++) for (let y = y0; y < y1; y++) s = add(s, rimOf(x, y));
  return s;
};
/** The holes about which a round goes: count its edges on the way to the left. */
export const about = (thread) => sheet.holes.map((k) => {
  const [x, y] = k.split(" ").map(Number);
  let n = 0;
  for (let i = 0; i <= x; i++) n += thread.has(`v ${i} ${y}`);
  return n % 2 === 1;
});

// ---- Nets to build: corners, edges [a, b], faces as lists of edges, and where they are drawn.
export const nets = (() => {
  const ball = () => {
    const at = [[0, -190], [165, 95], [-165, 95], [0, 62], [-54, -31], [54, -31]], edges = [[0, 1], [1, 2], [2, 0], [3, 4], [4, 5], [5, 3], [0, 4], [0, 5], [1, 5], [1, 3], [2, 3], [2, 4]];
    const find = (a, b) => edges.findIndex((e) => e.includes(a) && e.includes(b));
    const faces = [[0, 1, 2], [3, 4, 5], [0, 4, 5], [1, 5, 3], [2, 3, 4], [0, 1, 5], [1, 2, 3], [2, 0, 4]];
    return { V: 6, edges, faces: faces.map(([a, b, c]) => [find(a, b), find(b, c), find(c, a)]), draw: { edges: edges.map(([a, b]) => [[at[a], at[b]]]), faces: faces.map((f, i) => (i ? f.map((k) => at[k]) : null)), corners: at.map((p) => [p]) } };
  };
  // three by three squares whose sides are glued; with `twist` the right side is glued upside down
  const screen = (twist) => {
    const n = 3, w = 110, at = (x, y) => [x * w - 165, y * w - 165];
    const name = (x, y) => (x === n ? [0, twist ? (n - y) % n : y % n] : [x, y % n]), id = (x, y) => { const [a, b] = name(x, y); return a + n * b; };
    const edges = [], draw = { edges: [], faces: [], corners: Array.from({ length: 9 }, () => []) }, E = new Map();
    const edge = (kind, x, y) => {
      let k = [kind, x, y];
      if (kind === "h" && y === n) k = ["h", x, 0];
      if (kind === "v" && x === n) k = ["v", 0, twist ? n - 1 - y : y];
      const key = k.join(), p = at(x, y), q = kind === "h" ? at(x + 1, y) : at(x, y + 1);
      if (!E.has(key)) E.set(key, edges.length), edges.push([id(x, y), kind === "h" ? id(x + 1, y) : id(x, y + 1)]), draw.edges.push([]);
      const i = E.get(key);
      if (!draw.edges[i].some((o) => o.join() === [p, q].join())) draw.edges[i].push([p, q]);
      return i;
    };
    const faces = [];
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
      faces.push([edge("h", x, y), edge("v", x + 1, y), edge("h", x, y + 1), edge("v", x, y)]);
      draw.faces.push([at(x, y), at(x + 1, y), at(x + 1, y + 1), at(x, y + 1)]);
    }
    for (let y = 0; y <= n; y++) for (let x = 0; x <= n; x++) draw.corners[id(x, y)].push(at(x, y));
    return { V: 9, edges, faces, draw };
  };
  return { ball: ball(), torus: screen(false), klein: screen(true) };
})();

// ---- Sensors.
export const HEAR = Math.sqrt(3);
export const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const fence = [[0, 0], [1.6, -0.2], [3.2, 0], [4.8, -0.25], [6.3, 0.1], [6.7, 1.65], [6.2, 3.2], [4.7, 3.5], [3.1, 3.25], [1.5, 3.55], [0.1, 3.1], [-0.35, 1.5]];
export const inner = [[1.1, 0.95], [2.35, 0.8], [3.65, 1], [5, 1.05], [0.9, 2.2], [2.1, 2.1], [3.3, 2.25], [4.4, 2.2], [5.5, 2.15], [1.65, 1.55], [2.95, 1.6], [4.25, 1.55], [5.35, 0.75], [2.6, 2.7]];
/** Pairs and triples that hear each other, and the triangles whose rims add up to the fence, or null. The first `f` points are the fence. */
export function watch(points, f) {
  const edges = [], id = new Map(), tri = [];
  points.forEach((p, i) => points.slice(0, i).forEach((q, j) => dist(p, q) <= HEAR && (id.set(`${j} ${i}`, edges.length), edges.push([j, i]))));
  const e = (a, b) => id.get(a < b ? `${a} ${b}` : `${b} ${a}`);
  for (const [a, b] of edges) for (let c = b + 1; c < points.length; c++) if (e(a, c) !== undefined && e(b, c) !== undefined) tri.push([a, b, c]);
  const R = rows();
  for (const [a, b, c] of tri) R.add(set([e(a, b), e(b, c), e(a, c)]));
  const s = R.solve(set(Array.from({ length: f }, (_, i) => e(i, (i + 1) % f))));
  return { edges, tri, patch: s && s.map((i) => tri[i]) };
}
export const inside = ([x, y], poly) => poly.reduce((s, [a, b], i) => {
  const [c, d] = poly[(i + 1) % poly.length];
  return (b > y) !== (d > y) && x < a + ((y - b) * (c - a)) / (d - b) ? !s : s;
}, false);
/** A place inside the fence that no sensor watches, by a fine net of tests, or null. */
export function unwatched(points, poly, step = 0.04) {
  let worst = null, far = 1;
  for (let x = -0.4; x < 6.8; x += step) for (let y = -0.3; y < 3.6; y += step) {
    const d = Math.min(...points.map((p) => dist(p, [x, y])));
    if (d > far && inside([x, y], poly)) (far = d), (worst = [x, y]);
  }
  return worst;
}

// ---- Results on a net, split into heights and a round.
export function split(V, edges, values) {
  // the heights that fit best, with the sum 0: each corner is the mean of what its neighbours say
  let h = Array(V).fill(0);
  const A = Array.from({ length: V }, (_, i) => Array.from({ length: V }, (_, j) => 1 + edges.reduce((s, e) => s + (i === j ? e.includes(i) : -(e.includes(i) && e.includes(j))), 0)));
  const b = Array.from({ length: V }, (_, i) => edges.reduce((s, [x, y], k) => s + (x === i ? values[k] : y === i ? -values[k] : 0), 0));
  for (let i = 0; i < V; i++) {
    const p = A.slice(i).reduce((m, _, k) => (Math.abs(A[i + k][i]) > Math.abs(A[m][i]) ? i + k : m), i);
    [A[i], A[p]] = [A[p], A[i]], [b[i], b[p]] = [b[p], b[i]];
    for (let j = 0; j < V; j++) if (j !== i) {
      const f = A[j][i] / A[i][i];
      A[j] = A[j].map((v, k) => v - f * A[i][k]), (b[j] -= f * b[i]);
    }
  }
  h = b.map((v, i) => v / A[i][i]);
  return { heights: h, round: edges.map(([x, y], k) => values[k] - (h[x] - h[y])) };
}

// ---- The twisted band: five squares long, two high. The right side is the left one upside down.
export const strip = { w: 5, h: 2 };
/** The rim of a sum of squares with whole numbers, as { edge: number }. Squares turn with the clock: right along the upper side. */
export function bandRim(n) {
  const out = {}, put = (k, v) => (out[k] = (out[k] ?? 0) + v), { w, h } = strip;
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const v = n[y * w + x];
    put(`h ${x} ${y}`, v), put(`h ${x} ${y + 1}`, -v), put(`v ${x} ${y}`, -v);
    x + 1 < w ? put(`v ${x + 1} ${y}`, v) : put(`v 0 ${h - 1 - y}`, -v); // down the right side is up the left one
  }
  return out;
}

// ---- Two closed threads.
export const first = (t) => [150 * Math.cos(t), 150 * Math.sin(t)];
export const second = (t) => { const r = 150 + 62 * Math.cos(3 * t); return [r * Math.cos(t), r * Math.sin(t)]; };
/** Their crossings: where the second goes, and the sign (first direction, second direction). */
export const crossings = Array.from({ length: 6 }, (_, k) => {
  const t = Math.PI / 6 + (k * Math.PI) / 3, e = 1e-5, d = (f) => [0, 1].map((i) => (f(t + e)[i] - f(t - e)[i]) / (2 * e)), a = d(first), b = d(second);
  return { t, at: first(t), sign: Math.sign(a[0] * b[1] - a[1] * b[0]) };
});
export const linking = (over) => crossings.reduce((s, c, i) => s + (over[i] ? c.sign : 0), 0);

// ---- A cloud of points: when each hole begins and ends.
/** Bars [from, to, corners of the last face], only those with a length. `to` is Infinity if nothing fills the hole. */
export function bars(points) {
  const n = points.length, pieces = [];
  const d = (a, b) => dist(points[a], points[b]);
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
    pieces.push({ t: d(a, b), c: [a, b] });
    for (let c = b + 1; c < n; c++) pieces.push({ t: Math.max(d(a, b), d(a, c), d(b, c)), c: [a, b, c] });
  }
  pieces.sort((x, y) => x.t - y.t || x.c.length - y.c.length);
  const id = new Map(), edges = pieces.filter((x) => x.c.length === 2), up = Array.from({ length: n }, (_, i) => i), root = (i) => (up[i] === i ? i : root(up[i]));
  edges.forEach((e, i) => {
    id.set(e.c.join(), i);
    const [a, b] = e.c.map(root);
    e.makes = a === b;
    up[a] = b;
  });
  const lead = new Map(), out = [];
  for (const { t, c } of pieces) if (c.length === 3) {
    let x = set([id.get(`${c[0]},${c[1]}`), id.get(`${c[0]},${c[2]}`), id.get(`${c[1]},${c[2]}`)]);
    while (x && lead.has(top(x))) x ^= lead.get(top(x));
    if (!x) continue;
    lead.set(top(x), x);
    const e = edges[top(x)];
    e.ends = t;
    if (t > e.t + 1e-9) out.push([e.t, t]);
  }
  for (const e of edges) if (e.makes && e.ends === undefined) out.push([e.t, Infinity]);
  return { bars: out.sort((a, b) => a[0] - b[0]), edges };
}
export const clouds = {
  ring: Array.from({ length: 15 }, (_, i) => { const a = (2 * Math.PI * i) / 15 + 0.12 * Math.sin(5 * i), r = 1 + 0.13 * Math.sin(7 * i + 1); return [r * Math.cos(a), r * Math.sin(a)]; }),
  eight: Array.from({ length: 18 }, (_, i) => { const a = (2 * Math.PI * (i % 9)) / 9 + 0.1 * Math.sin(4 * i), left = i < 9, r = left ? 0.72 : 0.45; return [(left ? -0.55 : 0.78) + r * Math.cos(a), (left ? 0.05 : -0.1) + r * Math.sin(a + 0.05)]; }),
  hexagon: Array.from({ length: 6 }, (_, i) => [Math.cos((i * Math.PI) / 3), Math.sin((i * Math.PI) / 3)]),
  dust: [[-1, -0.6], [-0.7, 0.5], [-0.2, -0.9], [0.1, 0.1], [0.4, 0.9], [0.9, -0.3], [-0.5, -0.1], [0.6, 0.35], [-1.1, 0.1], [0.3, -0.45], [1.1, 0.6], [-0.25, 0.75], [0.75, -0.95], [-0.8, -1]],
};
