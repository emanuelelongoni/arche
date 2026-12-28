// The mathematics of the pieces, without any drawing.

/** How often a zigzag through whole heights 0…top is at each height: `on[k]` for the height k, `between[k]` for each height from k to k + 1. */
export function counts(heights, top) {
  const on = Array(top + 1).fill(0), between = Array(top).fill(0);
  heights.forEach((h) => on[h]++);
  for (let i = 1; i < heights.length; i++) {
    const a = Math.min(heights[i - 1], heights[i]), b = Math.max(heights[i - 1], heights[i]);
    if (a === b) on[a] = Infinity;
    for (let k = a; k < b; k++) {
      between[k]++;
      if (k > a) on[k]++;
    }
  }
  return { on, between };
}

const RAD = Math.PI / 180;
/** The height of the ground in centimetres, in the direction of `d` degrees. */
export const ground = (d) => 1.6 * Math.cos((2 * d - 50) * RAD) + 1.1 * Math.cos((3 * d + 20) * RAD) + 0.5 * Math.sin((6 * d + 35) * RAD) + 0.8 * Math.sin((d - 70) * RAD) + 0.6 * Math.cos((4 * d + 10) * RAD);
/** The sum of the heights under one pair of opposite feet minus that under the other, which stands `alpha` degrees further. */
export const gap = (d, alpha) => ground(d) + ground(d + 180) - ground(d + alpha) - ground(d + alpha + 180);

export const necklaces = ["1111111100000000", "1000011011110001", "0101111000110100"];
export const inWindow = (beads, from) => [...beads.slice(from, from + beads.length / 2)].filter((b) => b === "1").length;
/** Sixteen beads with an even number of dark ones, not 0 and not 16. */
export function mixed(random) {
  const dark = 2 * (2 + Math.floor(random() * 5)), b = Array.from({ length: 16 }, (_, i) => (i < dark ? "1" : "0"));
  for (let i = 15; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [b[i], b[j]] = [b[j], b[i]];
  }
  return b.join("");
}
/** Numbers from 0 to 1 that look random and are the same for the same seed. */
export const random = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

/** The heights of the two ways at equally spaced corners. No inner height occurs twice. */
export const ways = [[0, 0.62, 0.28, 0.8, 0.45, 1], [0, 0.4, 0.16, 0.72, 0.35, 1]];
export const height = (way, s) => {
  const n = way.length - 1, i = Math.min(n - 1, Math.floor(s * n));
  return way[i] + (way[i + 1] - way[i]) * (s * n - i);
};
const place = (way, i, h) => (i + (h - way[i]) / (way[i + 1] - way[i])) / (way.length - 1);
/** All pairs of places at the same height: straight pieces [[s, t], [s, t]]. */
export function net([f, g]) {
  const out = [];
  for (let i = 0; i < f.length - 1; i++) for (let j = 0; j < g.length - 1; j++) {
    const low = Math.max(Math.min(f[i], f[i + 1]), Math.min(g[j], g[j + 1])), high = Math.min(Math.max(f[i], f[i + 1]), Math.max(g[j], g[j + 1]));
    if (low < high) out.push([low, high].map((h) => [place(f, i, h), place(g, j, h)]));
  }
  return out;
}
/** The walk of the two climbers from the feet to the summit: the corners of the way of the point (s, t). */
export function walk(two) {
  const at = [0, 0], out = [[0, 0]];
  let up = true;
  for (let guard = 0; guard < 1000; guard++) {
    const ends = two.map((w, k) => [w[at[k]], w[at[k] + 1]]), stop = ends.map(([a, b]) => (up ? Math.max(a, b) : Math.min(a, b))), h = up ? Math.min(...stop) : Math.max(...stop);
    out.push([place(two[0], at[0], h), place(two[1], at[1], h)]);
    if (h === 1) return out;
    const k = stop[0] === h ? 0 : 1, right = ends[k][1] === h, corner = at[k] + (right ? 1 : 0), next = right ? at[k] + 1 : at[k] - 1, other = two[k][right ? corner + 1 : corner - 1];
    at[k] = next;
    up = other > h;
  }
}
/** The point after the part u of a way of straight pieces. */
export function along(points, u) {
  const d = points.slice(1).map((p, i) => Math.hypot(p[0] - points[i][0], p[1] - points[i][1]));
  let left = u * d.reduce((a, b) => a + b, 0);
  for (let i = 0; i < d.length; i++) {
    if (left <= d[i] || i === d.length - 1) {
      const c = Math.min(1, left / d[i]);
      return { point: [0, 1].map((k) => points[i][k] + c * (points[i + 1][k] - points[i][k])), passed: i };
    }
    left -= d[i];
  }
}

export const tent = (x) => (x <= 0.5 ? 2 * x : 2 - 2 * x);
/** A number with the period n for the function above: [numerator, denominator]. */
export const start = (n) => (n === 1 ? [2, 3] : n === 2 ? [2, 5] : [2, 2 ** n - 1]);
export function orbit(n) {
  let [p, q] = start(n);
  const out = [];
  for (let k = 0; k < n; k++) {
    out.push([p, q]);
    p = 2 * p <= q ? 2 * p : 2 * q - 2 * p;
  }
  return out;
}

/** The rim of the table, once around for u from 0 to 2π, and its direction. */
export const rim = (u) => [1.4 * Math.cos(u), Math.sin(u) * (1 - 0.16 * Math.cos(u))];
export const rimWay = (u) => [-1.4 * Math.sin(u), Math.cos(u) * (1 - 0.16 * Math.cos(u)) + 0.16 * Math.sin(u) ** 2];
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
export const length = (us) => us.reduce((s, u, i) => s + dist(rim(u), rim(us[(i + 1) % us.length])), 0);
/** The two angles, in degrees, between the rim and the sides at the point number i. */
export function angles(us, i) {
  const p = rim(us[i]), t = rimWay(us[i]);
  const to = (j, sign) => {
    const q = rim(us[j]), v = [q[0] - p[0], q[1] - p[1]];
    return Math.acos(Math.max(-1, Math.min(1, (sign * (v[0] * t[0] + v[1] * t[1])) / (Math.hypot(...v) * Math.hypot(...t) || 1)))) / RAD;
  };
  const n = us.length;
  return [to((i + 1) % n, 1), to((i + n - 1) % n, -1)];
}
/** Moves one point after the other to the best place, until nothing gets better. */
export function longest(us) {
  us = [...us];
  for (let step = 0.4; step > 1e-9; step *= 0.6)
    for (let again = 0; again < 30; again++)
      for (let i = 0; i < us.length; i++)
        for (const d of [step, -step]) {
          const v = us.map((u, j) => (j === i ? u + d : u));
          if (length(v) > length(us)) us = v;
        }
  return us;
}

/** What the greatest change within one step is, and from where to where. The end 0 of 1/x does not belong to it. */
export const graphs = {
  square: { f: (x) => x * x, end: 2, top: 4, worst: (d) => [2 - d, 2] },
  root: { f: Math.sqrt, end: 1, top: 1, worst: (d) => [0, d] },
  over: { f: (x) => 1 / x, end: 1, top: 12, worst: () => null },
};

/** The squares of the stage n in the order of the curve: [column, row], from below. */
export function hilbert(n) {
  // a square is given by its corner of entry, the way to the corner of exit, and the way across
  let list = [[[0, 0], [1, 0], [0, 1]]];
  for (let k = 0; k < n; k++)
    list = list.flatMap(([[x, y], [a, b], [c, d]]) => {
      const o = [2 * x, 2 * y], add = (p, ...v) => v.reduce(([s, t], [u, w]) => [s + u, t + w], p), e = [a, b], f = [c, d], me = [-a, -b], mf = [-c, -d];
      return [
        [o, f, e],
        [add(o, f), e, f],
        [add(o, f, e), e, f],
        [add(o, e, e, f), mf, me],
      ];
    });
  return list.map(([[x, y], [a, b], [c, d]]) => [x + (a + c - 1) / 2, y + (b + d - 1) / 2]);
}
