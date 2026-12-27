// The mathematics behind the pieces, without a page, so that check.mjs can test it.
const TAU = 2 * Math.PI;
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const lcm = (a, b) => (a / gcd(a, b)) * b;

// ---- Motions of the plane that do not turn it over: [k, x, y] sends z to e^(2πik/n) z + x + iy.
const near = (x) => Math.round(x * 1e5);
/** All motions made of a 1/m turn about 0 and a 1/n turn about 1, one round after the other. Those that go beyond `reach` are not followed. */
export function* pins(m, n, reach = 13, most = 7000) {
  const N = lcm(m, n), turn = Array.from({ length: N }, (_, k) => [Math.cos((TAU * k) / N), Math.sin((TAU * k) / N)]);
  const about = (k, cx) => [k, cx - cx * turn[k][0], -cx * turn[k][1]];
  const steps = [];
  for (let i = 1; i < m; i++) steps.push(about((N / m) * i, 0));
  for (let i = 1; i < n; i++) steps.push(about((N / n) * i, 1));
  const seen = new Set(["0,0,0"]);
  let last = [[0, 0, 0]], all = [...last];
  while (true) {
    yield { all, end: !last.length || all.length >= most, dust: all.length >= most, N };
    const next = [];
    for (const [k, x, y] of last)
      for (const [j, u, v] of steps) {
        const [c, s] = turn[j], g = [(k + j) % N, c * x - s * y + u, s * x + c * y + v];
        if (Math.hypot(g[1], g[2]) > reach || all.length + next.length >= most) continue;
        const key = `${g[0]},${near(g[1])},${near(g[2])}`;
        if (!seen.has(key)) seen.add(key), next.push(g);
      }
    last = next;
    all = all.concat(next);
  }
}
export const move = ([k, x, y], N, [p, q]) => {
  const c = Math.cos((TAU * k) / N), s = Math.sin((TAU * k) / N);
  return [c * p - s * q + x, s * p + c * q + y];
};
/** The smallest distance between two different places. */
export function closest(points, cell = 0.25) {
  let best = Infinity;
  const grid = new Map(), at = (i, j) => `${i},${j}`;
  for (const p of points) {
    const i = Math.floor(p[0] / cell), j = Math.floor(p[1] / cell);
    for (let a = i - 1; a <= i + 1; a++)
      for (let b = j - 1; b <= j + 1; b++)
        for (const q of grid.get(at(a, b)) ?? []) {
          const d = Math.hypot(p[0] - q[0], p[1] - q[1]);
          if (d > 1e-4) best = Math.min(best, d);
        }
    const k = at(i, j);
    grid.has(k) ? grid.get(k).push(p) : grid.set(k, [p]);
  }
  return best;
}
export const tidyPair = (m, n) => [m, n].every((x) => x === 2 || x === 4) || [m, n].every((x) => [2, 3, 6].includes(x));

/** The reflection of a point in the line through c with the direction a. */
export const reflect = ([x, y], a, [p, q] = [0, 0]) => {
  const c = Math.cos(2 * a), s = Math.sin(2 * a), u = x - p, v = y - q;
  return [c * u + s * v + p, s * u - c * v + q];
};

/** From an arrow v and its turns by 1/m: a shorter one that is not zero, or null. */
export function shorter([x, y], m) {
  const t = (k) => [x * Math.cos((TAU * k) / m) - y * Math.sin((TAU * k) / m), x * Math.sin((TAU * k) / m) + y * Math.cos((TAU * k) / m)];
  if (m === 5) return [x + t(2)[0], y + t(2)[1]];
  if (m > 6) return [t(1)[0] - x, t(1)[1] - y];
  return null;
}

// ---- Turns of a ball by their names [s, x, y, z].
export const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const unit = (a) => a.map((x) => x / Math.hypot(...a));
export const name = (axis, half) => [Math.cos(half), ...unit(axis).map((x) => x * Math.sin(half))];
/** First p, then q. */
export const follow = (p, q) => {
  const A = p.slice(1), B = q.slice(1), C = cross(B, A);
  return [p[0] * q[0] - dot(A, B), ...C.map((c, i) => p[0] * B[i] + q[0] * A[i] + c)];
};
export const turn = ([s, ...A], v) => {
  const t = cross(A, v).map((x) => 2 * x), u = cross(A, t);
  return v.map((x, i) => x + s * t[i] + u[i]);
};
const nameKey = (q) => {
  const f = q.find((x) => Math.abs(x) > 1e-6);
  return q.map((x) => Math.round((f < 0 ? -x : x) * 1e5) + 0).join();
};
/** All turns made of some turns. It stops at `most`, and says whether it was finished. */
export function closure(gens, most = 200) {
  const all = [[1, 0, 0, 0]], seen = new Set([nameKey(all[0])]);
  for (let i = 0; i < all.length; i++)
    for (const g of gens) {
      const h = follow(all[i], g), l = Math.hypot(...h), q = h.map((x) => x / l), k = nameKey(q);
      if (seen.has(k)) continue;
      if (all.length >= most) return { all, tidy: false };
      seen.add(k);
      all.push(q);
    }
  return { all, tidy: true };
}
const pointKey = (p) => p.map((x) => Math.round(x * 1e4) + 0).join();
/** The kinds of poles of a finite group: [{ order, points }], the largest order last. */
export function poles(all) {
  const count = new Map();
  for (const q of all) {
    const l = Math.hypot(q[1], q[2], q[3]);
    if (l < 1e-6) continue;
    for (const s of [1, -1]) {
      const p = q.slice(1).map((x) => (s * x) / l), k = pointKey(p);
      count.has(k) ? count.get(k).n++ : count.set(k, { p, n: 1 });
    }
  }
  const kinds = [], done = new Set();
  for (const [k, { p, n }] of count) {
    if (done.has(k)) continue;
    const points = new Map(all.map((g) => turn(g, p)).map((v) => [pointKey(v), v]));
    for (const j of points.keys()) done.add(j);
    kinds.push({ order: n + 1, points: [...points.values()] });
  }
  return kinds.sort((a, b) => a.order - b.order || a.points.length - b.points.length);
}
const pi = Math.PI, phi = (1 + Math.sqrt(5)) / 2;
export const groups = {
  pyramid: [name([0, 0, 1], pi / 4)],
  prism: [name([0, 0, 1], pi / 5), name([1, 0, 0], pi / 2)],
  brick: [name([0, 0, 1], pi / 2), name([1, 0, 0], pi / 2)],
  tetrahedron: [name([1, 1, 1], pi / 3), name([0, 0, 1], pi / 2)],
  cube: [name([1, 1, 1], pi / 3), name([0, 0, 1], pi / 4)],
  icosahedron: [name([1, 1, 1], pi / 3), name([0, 1, phi], pi / 5)],
};
const ringOf = (n, r, z, off = 0) => Array.from({ length: n }, (_, k) => [r * Math.cos((TAU * k) / n + off), r * Math.sin((TAU * k) / n + off), z]);
/** Corners and faces, to draw them. */
export const solids = {
  brick: box(0.8, 0.5, 0.33),
  pyramid: { at: [...ringOf(4, 0.8, -0.35, pi / 4), [0, 0, 0.85]], faces: [[3, 2, 1, 0], ...[0, 1, 2, 3].map((k) => [k, (k + 1) % 4, 4])] },
  prism: { at: [...ringOf(5, 0.8, -0.3), ...ringOf(5, 0.8, 0.3)], faces: [[4, 3, 2, 1, 0], [5, 6, 7, 8, 9], ...[0, 1, 2, 3, 4].map((k) => [k, (k + 1) % 5, ((k + 1) % 5) + 5, k + 5])] },
  tetrahedron: { at: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]].map((v) => v.map((x) => x * 0.5)), faces: [[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]] },
  cube: box(0.5, 0.5, 0.5),
};
function box(a, b, c) {
  const at = [];
  for (const z of [-c, c]) for (const [x, y] of [[-a, -b], [a, -b], [a, b], [-a, b]]) at.push([x, y, z]);
  return { at, faces: [[3, 2, 1, 0], [4, 5, 6, 7], [0, 1, 5, 4], [1, 2, 6, 5], [2, 3, 7, 6], [3, 0, 4, 7]] };
}
/** Two pins on a ball at the distance d: a 1/p turn about one and a 1/q turn about the other. */
export const twoPins = (p, q, d) => [[Math.sin(-d / 2), 0, Math.cos(d / 2)], [Math.sin(d / 2), 0, Math.cos(d / 2)]].map((a, i) => name(a, pi / (i ? q : p)));
export const deg = (x) => (x * 180) / pi;
/** The distances strictly between 0° and 180° at which the two pins make a finite group whose axes are not all in a prism. */
export function quiet(p, q) {
  const found = new Set();
  for (const g of ["tetrahedron", "cube", "icosahedron"]) {
    const all = poles(closure(groups[g]).all), of = (m) => all.filter((k) => k.order % m === 0).flatMap((k) => k.points);
    for (const a of of(p).slice(0, 1).concat(of(p))) for (const b of of(q)) found.add(Math.round(deg(Math.acos(Math.max(-1, Math.min(1, dot(a, b))))) * 1e6) / 1e6);
  }
  if (p === 2 || q === 2) found.add(90);
  return [...found].filter((d) => d > 0.01 && d < 179.99).sort((a, b) => a - b);
}

/** Twelve points: the top, a ring of five at the height h, and the opposite points. */
export const twelve = (h) => {
  const up = [[0, 0, 1], ...ringOf(5, Math.sqrt(1 - h * h), h)];
  return [...up, ...up.map((p) => p.map((x) => -x))];
};

// ---- Patterns. A motion is [a, b, c, d, x, y]: (p, q) goes to (ap + bq + x, cp + dq + y).
export const after = (g, h) => [g[0] * h[0] + g[1] * h[2], g[0] * h[1] + g[1] * h[3], g[2] * h[0] + g[3] * h[2], g[2] * h[1] + g[3] * h[3], g[0] * h[4] + g[1] * h[5] + g[4], g[2] * h[4] + g[3] * h[5] + g[5]];
export const put = (g, [p, q]) => [g[0] * p + g[1] * q + g[4], g[2] * p + g[3] * q + g[5]];
const about = (n, [p, q] = [0, 0]) => {
  const c = Math.cos(TAU / n), s = Math.sin(TAU / n);
  return [c, -s, s, c, p - c * p + s * q, q - s * p - c * q];
};
const hex = [[1, 0], [0.5, Math.sqrt(3) / 2]], sq = [[1, 0], [0, 1]], rect = [[1.25, 0], [0, 0.95]], slant = [[1.1, 0], [0.32, 0.95]], rhomb = [[0.8, 0.55], [0.8, -0.55]];
const [w, h] = [1.25, 0.95];
const X = [-1, 0, 0, 1, 0, 0], Y = [1, 0, 0, -1, 0, 0];
/** The seventeen bills: c centres, b corners, o borders, x twists, h handles; a lattice and motions that make a pattern of this kind. */
export const seventeen = [
  { bill: { c: [], b: [], o: 0, x: 0, h: 1 }, net: slant, gens: [] },
  { bill: { c: [2, 2, 2, 2], b: [], o: 0, x: 0, h: 0 }, net: slant, gens: [about(2)] },
  { bill: { c: [3, 3, 3], b: [], o: 0, x: 0, h: 0 }, net: hex, gens: [about(3)] },
  { bill: { c: [2, 4, 4], b: [], o: 0, x: 0, h: 0 }, net: sq, gens: [about(4)] },
  { bill: { c: [2, 3, 6], b: [], o: 0, x: 0, h: 0 }, net: hex, gens: [about(6)] },
  { bill: { c: [], b: [2, 2, 2, 2], o: 1, x: 0, h: 0 }, net: rect, gens: [X, Y] },
  { bill: { c: [], b: [3, 3, 3], o: 1, x: 0, h: 0 }, net: hex, gens: [about(3), X] },
  { bill: { c: [], b: [2, 4, 4], o: 1, x: 0, h: 0 }, net: sq, gens: [about(4), X] },
  { bill: { c: [], b: [2, 3, 6], o: 1, x: 0, h: 0 }, net: hex, gens: [about(6), X] },
  { bill: { c: [2], b: [2, 2], o: 1, x: 0, h: 0 }, net: rhomb, gens: [X, Y] },
  { bill: { c: [3], b: [3], o: 1, x: 0, h: 0 }, net: hex, gens: [about(3), Y] },
  { bill: { c: [4], b: [2], o: 1, x: 0, h: 0 }, net: sq, gens: [about(4), [0, -1, -1, 0, 0.5, 0.5]] },
  { bill: { c: [2, 2], b: [], o: 1, x: 0, h: 0 }, net: rect, gens: [about(2), [-1, 0, 0, 1, w / 2, 0]] },
  { bill: { c: [2, 2], b: [], o: 0, x: 1, h: 0 }, net: rect, gens: [about(2), [-1, 0, 0, 1, w / 2, h / 2]] },
  { bill: { c: [], b: [], o: 2, x: 0, h: 0 }, net: rect, gens: [X] },
  { bill: { c: [], b: [], o: 1, x: 1, h: 0 }, net: rhomb, gens: [X] },
  { bill: { c: [], b: [], o: 0, x: 2, h: 0 }, net: rect, gens: [[-1, 0, 0, 1, 0, h / 2]] },
];
export const bill = (o) => `${[...o.c].sort().join("")}|${[...o.b].sort().join("")}|${o.o}|${o.x}|${o.h}`;
/** What a bill costs, in twelfths of a half, so that nothing is rounded: 2 is 240. */
export const cost = (o) => 120 * (o.o + o.x + 2 * o.h) + o.c.reduce((s, m) => s + 120 - 120 / m, 0) + o.b.reduce((s, m) => s + 60 - 60 / m, 0);
/** Coordinates in the lattice. */
export const inNet = ([[a, b], [c, d]], [x, y]) => {
  const D = a * d - b * c;
  return [(x * d - y * c) / D, (a * y - b * x) / D];
};
const frac = (x) => {
  const f = x - Math.floor(x + 1e-7);
  return Math.abs(f) < 1e-6 ? 0 : f;
};
/** The motions of a pattern up to its shifts, each with its shift part in one cell. */
export function cosets({ net, gens }) {
  const key = (g) => g.map((x) => Math.round(x * 1e4) + 0).join();
  const low = (g) => {
    const [u, v] = inNet(net, [g[4], g[5]]).map(frac);
    return [...g.slice(0, 4), u * net[0][0] + v * net[1][0], u * net[0][1] + v * net[1][1]];
  };
  const all = [[1, 0, 0, 1, 0, 0]], seen = new Set([key(all[0])]);
  for (let i = 0; i < all.length; i++)
    for (const s of gens) {
      const n = low(after(s, all[i])), k = key(n);
      if (!seen.has(k)) seen.add(k), all.push(n);
    }
  return all;
}
/** All motions of a pattern that keep the middle of the cell within a distance. */
export function around(pattern, reach) {
  const out = [], { net } = pattern, n = Math.ceil(reach / 0.7) + 2;
  for (const g of cosets(pattern))
    for (let i = -n; i <= n; i++)
      for (let j = -n; j <= n; j++) {
        const m = [...g.slice(0, 4), g[4] + i * net[0][0] + j * net[1][0], g[5] + i * net[0][1] + j * net[1][1]];
        if (Math.hypot(m[4], m[5]) < reach) out.push(m);
      }
  return out;
}

// ---- The bag: a piece of paper that is a figure and its mirror image in the line PQ.
const tri = (a, b) => {
  // P = (0,0), Q = (1,0), the angles a at P and b at Q
  const x = Math.tan(b) / (Math.tan(a) + Math.tan(b));
  return [[0, 0], [1, 0], [x, x * Math.tan(a)]];
};
export const bags = {
  "3, 3, 3": { at: tri(pi / 3, pi / 3), order: [3, 3, 3] },
  "4, 4, 2": { at: [[0, 0], [1, 0], [0, 1]], order: [2, 4, 4] },
  "6, 3, 2": { at: tri(pi / 6, pi / 3), order: [6, 3, 2] },
  "2, 2, 2, 2": { at: [[0, 0], [1, 0], [1, 0.62], [0, 0.62]], order: [2, 2, 2, 2] },
};
export function tiles({ at, order }, reach) {
  const gens = at.flatMap((p, i) => Array.from({ length: order[i] - 1 }, (_, k) => {
    let g = about(order[i], p), r = g;
    for (let j = 0; j < k; j++) r = after(g, r);
    return r;
  }));
  const key = (g) => g.map((x) => Math.round(x * 1e4) + 0).join();
  const all = [[1, 0, 0, 1, 0, 0]], seen = new Set([key(all[0])]);
  for (let i = 0; i < all.length; i++)
    for (const s of gens) {
      const n = after(s, all[i]), k = key(n);
      if (Math.hypot(n[4] - 0.5, n[5]) < reach && !seen.has(k)) seen.add(k), all.push(n);
    }
  return all;
}

// ---- Three mirrors with the angles 180°/p, 180°/q, 180°/r in the world that fits.
export function world(p, q, r) {
  const s = 1 / p + 1 / q + 1 / r, kind = Math.abs(s - 1) < 1e-9 ? 0 : s > 1 ? 1 : -1;
  const [a, b, c] = [pi / p, pi / q, pi / r], cos = Math.cos;
  const n1 = [0, 1], n2 = [Math.sin(c), -cos(c)], n3 = [-(cos(a) + cos(b) * cos(c)) / Math.sin(c), -cos(b)];
  const z = kind ? Math.sqrt(Math.abs(1 - n3[0] ** 2 - n3[1] ** 2)) : 1;
  const G = [[1, -cos(c), -cos(b)], [-cos(c), 1, -cos(a)], [-cos(b), -cos(a), 1]];
  /** The three heights over the mirrors for a place of the picture, or null outside. For the ball and the disc the picture has the radius 1. */
  const heights = (x, y, scale = 3.4) => {
    const l = x * x + y * y;
    if (kind && l >= 1) return null;
    const v = kind === 1 ? [x, y, Math.sqrt(1 - l)] : kind === 0 ? [x * scale, y * scale, 1] : [(2 * x) / (1 - l), (2 * y) / (1 - l), (1 + l) / (1 - l)];
    return [n1, n2, [...n3, z]].map((n) => n[0] * v[0] + n[1] * v[1] + (n[2] ?? 0) * v[2]);
  };
  /** How many mirrors lie between this place and the first triangle, or -1 if one does not arrive. */
  const crossings = (h) => {
    for (let k = 0; k < 400; k++) {
      const i = h[0] < -1e-12 ? 0 : h[1] < -1e-12 ? 1 : h[2] < -1e-12 ? 2 : -1;
      if (i < 0) return k;
      const t = 2 * h[i];
      h = h.map((x, j) => x - t * G[i][j]);
    }
    return -1;
  };
  return { kind, G, heights, crossings };
}

// ---- Walks along ten arrows, and their twins. A place is [n0, n1, n2, n3], the sum of n_k w^k with w a fifth of a turn.
const W = Array.from({ length: 5 }, (_, k) => [Math.cos((TAU * k) / 5), Math.sin((TAU * k) / 5)]);
export const place = (n) => [0, 1].map((i) => n.reduce((s, x, k) => s + x * W[k][i], 0));
export const twin = (n) => [0, 1].map((i) => n.reduce((s, x, k) => s + x * W[(3 * k) % 5][i], 0));
export const fifth = ([a, b, c, d]) => [-d, a - d, b - d, c - d];
export const tenth = (n) => fifth(fifth(fifth(n))).map((x) => -x + 0);
export const arrows = Array.from({ length: 10 }).reduce((l) => [...l, l.length ? tenth(l[l.length - 1]) : [1, 0, 0, 0]], []);
export const kept = (n, r = 2) => Math.hypot(...twin(n)) <= r + 1e-9;
/** All places that are kept, up to a distance, found by walking. */
export function sieve(reach, r = 2) {
  const all = [[0, 0, 0, 0]], seen = new Set(["0,0,0,0"]);
  for (let i = 0; i < all.length; i++)
    for (const a of arrows) {
      const n = all[i].map((x, k) => x + a[k]), k = n.join();
      if (seen.has(k) || !kept(n, r) || Math.hypot(...place(n)) > reach) continue;
      seen.add(k);
      all.push(n);
    }
  return all;
}
