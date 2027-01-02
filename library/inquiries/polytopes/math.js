// Solids as lists of demands, corners, edges, arriving edges, and the polynomials of the text.
export const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const EPS = 1e-9;

/** A solid in space from demands [normal, limit]: its corners, its walls as rings of corners, its edges. */
export function solid(demands) {
  const corners = [], n = demands.length;
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) for (let k = 0; k < j; k++) {
    const [[a, p], [b, q], [c, r]] = [demands[i], demands[j], demands[k]], bc = cross(b, c), D = dot(a, bc);
    if (Math.abs(D) < 1e-7) continue;
    const ca = cross(c, a), ab = cross(a, b), x = [0, 1, 2].map((m) => (p * bc[m] + q * ca[m] + r * ab[m]) / D);
    if (demands.every(([u, l]) => dot(u, x) <= l + EPS) && !corners.some((v) => Math.hypot(...v.map((t, m) => t - x[m])) < 1e-7)) corners.push(x);
  }
  const walls = [], kept = [];
  for (const d of demands) {
    const [u, l] = d, on = corners.map((_, i) => i).filter((i) => Math.abs(dot(u, corners[i]) - l) < 1e-7);
    if (on.length < 3) continue;
    const m = [0, 1, 2].map((t) => on.reduce((s, i) => s + corners[i][t], 0) / on.length), e = corners[on[0]].map((x, t) => x - m[t]), f = cross(u, e);
    const angle = (i) => { const w = corners[i].map((x, t) => x - m[t]); return Math.atan2(dot(w, f) / Math.hypot(...f), dot(w, e) / Math.hypot(...e)); };
    walls.push(on.sort((i, j) => angle(i) - angle(j)));
    kept.push(d);
  }
  const seen = new Map();
  walls.forEach((ring, w) => ring.forEach((a, i) => {
    const b = ring[(i + 1) % ring.length], key = a < b ? `${a} ${b}` : `${b} ${a}`;
    seen.set(key, [...(seen.get(key) ?? []), w]);
  }));
  return { demands: kept, corners, walls, edges: [...seen].map(([k, w]) => ({ ends: k.split(" ").map(Number), walls: w })) };
}
const box = [[[1, 0, 0], 1], [[-1, 0, 0], 1], [[0, 1, 0], 1], [[0, -1, 0], 1], [[0, 0, 1], 1], [[0, 0, -1], 1]];
export const cube = () => solid(box);
const s3 = 1 / Math.sqrt(3), ring = (n, t = 0) => Array.from({ length: n }, (_, i) => [Math.cos(t + (2 * Math.PI * i) / n), Math.sin(t + (2 * Math.PI * i) / n), 0]);
export const solids = {
  cut: () => solid([...box, [[s3, s3, s3], 1.15]]),
  prism: () => solid([...ring(5, 0.3).map((u) => [u, 0.95]), [[0, 0, 1], 0.9], [[0, 0, -1], 0.9]]),
  odd: () => solid([...box, [[s3, s3, s3], 1.15], [[-s3, s3, -s3], 1.05], [[0.6, 0, -0.8], 1.12], [[-0.8, -0.6, 0], 1.08]]),
  pyramid: () => solid([...ring(4, Math.PI / 4).map(([x, y]) => [[x, y, 0.62], 0.62]), [[0, 0, -1], 0.75]]),
};
/** Cut at the corner i; `deep` from 0 to 1 says how far the knife goes. */
export function knife({ corners, demands }, i, deep) {
  const v = corners[i], on = demands.filter(([u, l]) => Math.abs(dot(u, v) - l) < 1e-7), m = [0, 1, 2].map((t) => on.reduce((s, [u]) => s + u[t], 0)), len = Math.hypot(...m), u = m.map((t) => t / len);
  const hs = corners.map((x) => dot(u, x)), top = dot(u, v), low = Math.min(...hs);
  return [u, top - deep * (top - low)];
}
/** Can one trust the numbers? A solid that is too small or has corners too close together for the tolerances above gives wrong ones. */
export const sound = ({ corners, walls, edges }) =>
  corners.length > 3 && corners.length - edges.length + walls.length === 2 && edges.every((e) => e.walls.length === 2) && [0, 1, 2].some((m) => Math.max(...corners.map((c) => c[m])) - Math.min(...corners.map((c) => c[m])) > 0.2);
export const goes = ({ corners }, [u, l]) => corners.map((x, i) => i).filter((i) => dot(u, corners[i]) > l + 1e-7);
export const cut = ({ demands }, d) => solid([...demands, d]);
export const cutWords = (before, after) => {
  const d = after.corners.length - before.corners.length, w = after.walls.length - before.walls.length, say = (x, a) => (x === 0 ? `as many ${a}s as before` : `${many(Math.abs(x), a)} ${x > 0 ? "more" : "fewer"}`);
  return `This cut brought ${say(d, "corner")} and ${say(w, "wall")}.`;
};

/** Turn: first about the vertical axis, then towards the viewer. */
export const turned = (corners, a, b) => corners.map(([x, y, z]) => {
  const u = x * Math.cos(a) - y * Math.sin(a), v = x * Math.sin(a) + y * Math.cos(a);
  return [u, v * Math.cos(b) - z * Math.sin(b), v * Math.sin(b) + z * Math.cos(b)];
});
/** For each corner, how many of its edges come from below. */
export const arrivals = (heights, edges) => {
  const n = heights.map(() => 0);
  for (const { ends: [a, b] } of edges) n[heights[a] > heights[b] ? a : b]++;
  return n;
};
export const tally = (list, d) => Array.from({ length: d + 1 }, (_, i) => list.filter((x) => x === i).length);
export const apart = (heights) => [...heights].sort((a, b) => a - b).every((h, i, all) => !i || h - all[i - 1] > 1e-3);

/** Two yards: polygons with a and b sides, hung so that no two pairs are equally high. */
export function yards(a, b) {
  const yard = (n, t) => Array.from({ length: n }, (_, i) => [Math.cos(t + (2 * Math.PI * i) / n), Math.sin(t + (2 * Math.PI * i) / n)]);
  const A = yard(a, 0.37), B = yard(b, 1.13), pairs = [];
  A.forEach((p, i) => B.forEach((q, j) => pairs.push({ i, j, h: p[1] + 0.779 * q[1] })));
  const below = (P, i) => [(i + 1) % P.length, (i + P.length - 1) % P.length].filter((k) => P[k][1] < P[i][1]);
  for (const p of pairs) (p.ada = below(A, p.i)), (p.ben = below(B, p.j)), (p.n = p.ada.length + p.ben.length);
  return { A, B, pairs: pairs.sort((p, q) => p.h - q.h) };
}

/** The value at t of the product of (t - z). */
export const product = (zeros, t) => zeros.reduce((s, z) => s * (t - z), 1);
/** Is the curve with these zeros, turned over if need be, never negative at 1, ..., n? Returns the sign, or 0. */
export function side(zeros, n) {
  const v = Array.from({ length: n }, (_, i) => product(zeros, i + 1)).filter((x) => x);
  return v.every((x) => x > 0) ? 1 : v.every((x) => x < 0) ? -1 : 0;
}
export const choose = (n, k) => (k < 0 || k > n ? 0 : Array.from({ length: k }, (_, i) => i).reduce((s, i) => (s * (n - i)) / (i + 1), 1));
export const most = (n, d) => { const m = Math.floor(d / 2); return d % 2 ? 2 * choose(n - m - 1, m) : choose(n - m, m) + choose(n - m - 1, m - 1); };

/** The map of the nearest shops: which pairs have a border, and the part of the line in the middle that is the border. */
export function borders(shops) {
  const out = [];
  shops.forEach((p, i) => shops.forEach((q, j) => {
    if (j >= i) return;
    const m = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], d = [q[1] - p[1], p[0] - q[0]];
    let lo = -Infinity, hi = Infinity;
    shops.forEach((r, k) => {
      if (k === i || k === j) return;
      // nearer to p than to r at m + t d:  2 (r - p) . (m + t d) <= |r|² - |p|²
      const w = [r[0] - p[0], r[1] - p[1]], c = (dot(r, r) - dot(p, p)) / 2 - dot(w, m), s = dot(w, d);
      if (Math.abs(s) < 1e-9) c < 0 && ((lo = 1), (hi = 0));
      else if (s > 0) hi = Math.min(hi, c / s);
      else lo = Math.max(lo, c / s);
    });
    if ((hi - lo) * Math.hypot(...d) > 0.01) out.push({ i: j, j: i, m, d, lo, hi });
  }));
  return out;
}
/** Cut a segment m + t d, lo < t < hi, to the box [0, w] x [0, h]. */
export function inBox({ m, d, lo, hi }, w, h) {
  for (const [a, b, top] of [[m[0], d[0], w], [m[1], d[1], h]]) {
    if (Math.abs(b) < 1e-9) { if (a < 0 || a > top) return null; continue; }
    const [s, t] = [-a / b, (top - a) / b].sort((x, y) => x - y);
    lo = Math.max(lo, s), hi = Math.min(hi, t);
  }
  return hi > lo ? [[m[0] + lo * d[0], m[1] + lo * d[1]], [m[0] + hi * d[0], m[1] + hi * d[1]]] : null;
}
export const borderWords = (list, n, unseen) => {
  const pairs = (n * (n - 1)) / 2;
  return `${many(list.length, "border")} long enough to be counted, for ${pairs} pairs of bakeries. ${list.length === pairs ? "Each two are neighbours." : `${many(pairs - list.length, "pair has", "pairs have")} no border of this length.`}${unseen ? ` ${many(unseen, "border lies", "borders lie")} outside the picture.` : ""}`;
};

export const point = (t) => [t, t * t, t ** 3];
/** The ball through p(s) and p(u) with all other points of the curve outside. */
export function ball(s, u) {
  const e = s + u, m = s * u, a = 2 * e, b = 1 + 3 * e * e - 2 * m, P = [m * m, -2 * e * m, e * e + 2 * m, -2 * e, 1], Q = [b, a, 1], R = Array(7).fill(0);
  P.forEach((x, i) => Q.forEach((y, j) => (R[i + j] += x * y)));
  const c = [-R[1] / 2, (1 - R[2]) / 2, -R[3] / 2];
  return { c, r: Math.sqrt(dot(c, c) - R[0]), R };
}

/** A small ball through the points i and j of a list with all others outside, by at least `gap` in the squares. */
export function smallBall(pts, i, j, gap = 0.03) {
  const p = pts[i], q = pts[j], row = (r, extra) => [r.map((x, m) => x - p[m]), (dot(r, r) - dot(p, p) - extra) / 2];
  const rows = [row(q, 0), ...pts.flatMap((r, k) => (k === i || k === j ? [] : [row(r, gap)]))], held = rows.map(() => 0);
  let c = p.map((x, m) => (x + q[m]) / 2);
  // go to each half space in turn, and remember what each has pushed
  for (let t = 0; t < 20000; t++)
    rows.forEach(([u, l], k) => {
      const want = held[k] + (dot(u, c) - l) / dot(u, u), next = k ? Math.max(0, want) : want, d = next - held[k];
      c = c.map((x, m) => x - d * u[m]);
      held[k] = next;
    });
  return { c, r: Math.hypot(...p.map((x, m) => x - c[m])) };
}

/** The squeezed cube: the corner that belongs to a choice of limits (0 for the lower one). */
export const squeezed = (bits, q = 0.3) => bits.reduce((x, b, k) => [...x, k ? (b ? 1 - q * x[k - 1] : q * x[k - 1]) : b], []);
export function longWay(d) {
  if (d === 1) return [[0], [1]];
  const w = longWay(d - 1);
  return [...w.map((x) => [...x, 0]), ...w.reverse().map((x) => [...x, 1])];
}

/** The net of the cube: corners 0 to 7 in binary, edges between those that differ in one place. */
export const net = [];
for (let a = 0; a < 8; a++) for (const b of [1, 2, 4]) if (!(a & b)) net.push([a, a | b]);
/** `up[i]` says whether the arrow i goes from the first to the second end. */
export const arrive = (up) => { const n = Array(8).fill(0); net.forEach(([a, b], i) => n[up[i] ? b : a]++); return n; };
export const total = (up) => arrive(up).reduce((s, n) => s + 2 ** n, 0);
export function round(up) {
  const left = new Set([0, 1, 2, 3, 4, 5, 6, 7]);
  for (let go = true; go; ) {
    go = false;
    for (const v of left) if (!net.some(([a, b], i) => { const [from, to] = up[i] ? [a, b] : [b, a]; return to === v && left.has(from); })) left.delete(v), (go = true);
  }
  return left.size > 0;
}
/** Arrows that lead nowhere in a circle, with the sum 36. At least four must be turned round to reach 27. */
export const firstArrows = net.map((_, i) => !!(888 & (1 << i)));
export const netWords = (up) => {
  if (round(up)) return "Some arrows lead round in a circle. That is not allowed.";
  const s = total(up);
  return `The sum is ${s}. ${s === 27 ? "It cannot be smaller." : "It can be smaller."}`;
};
