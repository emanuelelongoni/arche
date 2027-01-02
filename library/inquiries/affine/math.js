// The mathematics of the pieces, without a page. Points and arrows are [x, y].
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
/** Points (or arrows) with weights. */
export const sum = (w, p) => p[0].map((_, k) => w.reduce((s, x, i) => s + x * p[i][k], 0));
export const jump = (x, stone) => sum([2, -1], [stone, x]);
/** Start and the places after each of `n` jumps over the stones in turn. */
export const way = (x, stones, n) => {
  const out = [x];
  for (let i = 0; i < n; i++) out.push(jump(out.at(-1), stones[i % stones.length]));
  return out;
};
const cross = ([a, b], [c, d]) => a * d - b * c;
export const area = (a, b, c) => cross(sum([1, -1], [b, a]), sum([1, -1], [c, a])) / 2;
/** The three weights of `p` for the corners a, b, c. */
export const names = (p, [a, b, c]) => {
  const all = area(a, b, c);
  return [area(p, b, c) / all, area(a, p, c) / all, area(a, b, p) / all];
};

/** The ellipse that touches the three sides and has its centre at the weights `w` (each between 0 and 1/2): its centre, two arrows u, v with the points c + u cos t + v sin t, and its part of the triangle. */
export function inside(w, corners) {
  const [f, g, h] = w.map((x) => 1 - 2 * x), Q = [[0, h, g], [h, 0, f], [g, f, 0]], M = [corners.map((p) => p[0]), corners.map((p) => p[1]), [1, 1, 1]];
  const D = M.map((r) => M.map((s) => r.reduce((t, x, i) => t + x * s.reduce((u, y, k) => u + Q[i][k] * y, 0), 0)));
  const n = D[2][2], c = [D[0][2] / n, D[1][2] / n], E = [0, 1].map((i) => [0, 1].map((k) => c[i] * c[k] - D[i][k] / n));
  const l = Math.sqrt(E[0][0]), m = E[0][1] / l, o = Math.sqrt(Math.max(0, E[1][1] - m * m));
  return { c, u: [l, m], v: [0, o], part: Math.PI * Math.sqrt(f * g * h) };
}
export const point = ({ c, u, v }, t) => sum([1, Math.cos(t), Math.sin(t)], [c, u, v]);

/** Pour from jug i to jug k. */
export const pour = (now, sizes, i, k) => {
  const much = Math.min(now[i], sizes[k] - now[k]), next = [...now];
  next[i] -= much;
  next[k] += much;
  return next;
};

/** A drawing of a cube by its three arrows: the edge of a cube with this shadow, the angle (degrees) between the light and the upright on the paper, and the sum of the three squares as a complex number. */
export function cube(arms) {
  const u = arms.map((a) => a[0]), v = arms.map((a) => a[1]), dot = (x, y) => x.reduce((s, t, i) => s + t * y[i], 0);
  const A = dot(u, u), B = dot(v, v), C = dot(u, v), r = Math.hypot((A - B) / 2, C), big = Math.sqrt((A + B) / 2 + r), small = Math.sqrt(Math.max(0, (A + B) / 2 - r));
  return { edge: small, slant: (Math.acos(Math.min(1, small / big)) * 180) / Math.PI, square: [A - B, 2 * C] };
}
/** The three arrows of a cube with the edge s in upright light. */
export function upright(random, s) {
  const q = Array.from({ length: 4 }, () => random() - 0.5), n = Math.hypot(...q), [a, b, c, d] = q.map((x) => x / n);
  return [
    [a * a + b * b - c * c - d * d, 2 * (b * c + a * d)],
    [2 * (b * c - a * d), a * a - b * b + c * c - d * d],
    [2 * (b * d + a * c), 2 * (c * d - a * b)],
  ].map((p) => p.map((x) => s * x));
}

/** Mean of the A readings minus mean of the B readings, if the stones differ by `truth` and the zero moves by d each time. */
export const weigh = (order, truth, d) => {
  const mean = (c) => {
    const at = [...order].flatMap((x, i) => (x === c ? [i + 1] : []));
    return at.reduce((s, i) => s + i * d, 0) / at.length;
  };
  return truth + mean("A") - mean("B");
};

/** The fourth and fifth corner, the centre, and two arrows of the own circle, for three corners in a row. k = 1 pentagon, k = 2 star. */
export function ring([p, q, r], k) {
  const t = (2 * Math.PI * k) / 5, m = 2 * Math.cos(t), s = sum([1, m + 1, -m - 1], [p, r, q]), e = sum([1, m + 1, -m - 1], [q, s, r]);
  const c = sum([1 / (2 - m), 1 / (2 - m), -m / (2 - m)], [p, r, q]), z = 1 / (2 * Math.sin(t));
  return { corners: [p, q, r, s, e], c, u: sum([1, -1], [q, c]), v: sum([z, -z], [r, p]) };
}

/** The plane with nine points. */
export const all = [0, 1, 2].flatMap((y) => [0, 1, 2].map((x) => [x, y]));
const mod = (x) => ((x % 3) + 3) % 3;
export const nine = (w, p) => sum(w, p).map(mod);
export const third = (p, q) => nine([-1, -1], [p, q]);
export const equal = (p, q) => p[0] === q[0] && p[1] === q[1];
export const inLine = (a, b, c) => equal(c, third(a, b)) || equal(a, b) || equal(b, c) || equal(a, c);
/** The three medians of a triangle, each as its three points: corner, middle of the other side, and one more. */
export const medians = (t) => t.map((a, i) => {
  const m = third(t[(i + 1) % 3], t[(i + 2) % 3]); // the middle is the third point of the side
  return [a, m, third(a, m)];
});
