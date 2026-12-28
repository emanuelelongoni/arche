// The mathematics of the pieces, without a page.
export const R2 = Math.SQRT2;

// ---- pins: a cubic with four pins
/** The threads at the time t: rows of 4, 3, 2 and 1 points. */
export const threads = (P, t) => {
  const rows = [P];
  while (rows.at(-1).length > 1) {
    const r = rows.at(-1);
    rows.push(r.slice(1).map((q, i) => q.map((x, k) => (1 - t) * r[i][k] + t * x)));
  }
  return rows;
};
export const at = (P, t) => threads(P, t)[3][0];
/** The pins of the first half. */
export const half = (P) => threads(P, 0.5).map((r) => r[0]);
/** Pins of one coordinate to the numbers a, b, c, d of a + bt + ct² + dt³, and back. */
export const powers = ([p, q, r, s]) => [p, 3 * q - 3 * p, 3 * r - 6 * q + 3 * p, s - 3 * r + 3 * q - p];
export const pinsOf = ([a, b, c, d]) => [a, a + b / 3, a + (2 * b) / 3 + c / 3, a + b + c + d];

// ---- triangle: a row from the left edge of its differences
/** The rows of the triangle: the first has n entries, and each has the differences of the one before. */
export const triangle = (edge, n) => {
  const rows = [];
  for (let k = n - 1; k >= 0; k--) {
    const row = [edge[k] ?? 0];
    for (let i = 1; i < n - k; i++) row.push(row[i - 1] + rows[0][i - 1]);
    rows.unshift(row);
  }
  return rows;
};
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
/** The polynomial with these coordinates in the basis x over k, written in powers of x: fractions [over, under], constant first. */
export const inPowers = (edge) => {
  let over = Array(edge.length).fill(0), base = [1], fact = 1;
  const all = 720; // enough for k up to 6
  edge.forEach((c, k) => {
    if (k) {
      const next = Array(base.length + 1).fill(0);
      base.forEach((x, i) => ((next[i + 1] += x), (next[i] -= (k - 1) * x)));
      base = next;
      fact *= k;
    }
    base.forEach((x, i) => (over[i] += (c * x * all) / fact));
  });
  return over.map((x) => {
    const g = gcd(x, all) || 1;
    return [x / g, all / g];
  });
};
export const edges = {
  regions: [1, 1, 1, 1, 1, 0, 0],
  doubling: [1, 1, 1, 1, 1, 1, 1],
  squares: [0, 1, 2, 0, 0, 0, 0],
  cubes: [0, 1, 6, 6, 0, 0, 0],
};

// ---- ramp: numbers a + b√2
export const value = ([a, b]) => a + b * R2;
/** Is the large dot where the task wants it? */
export const reached = ([a, b]) => Math.abs(value([a, b])) <= 0.1 && Math.abs(a) >= 7;

// ---- strange: cut off the largest square. A length is m + n·w with whole m and n, where w is the width.
export const widths = { fraction: { w: 7 / 5, name: "$\\frac75$", other: null }, root: { w: R2, name: "$\\sqrt2$", other: -1 } };
export const start = () => ({ x: [0, 1], y: [1, 0], squares: [] });
const size = ([m, n], w) => m + n * w;
/** The next square, or null if nothing is left. The corner of the rest is kept in the same numbers. */
export const cut = (s, w) => {
  const a = size(s.x, w), b = size(s.y, w), e = 1e-7;
  if (a < e || b < e) return null;
  const at0 = s.at ?? [[0, 0], [0, 0]], less = (p, q) => p.map((v, i) => v - q[i]), more = (p, q) => p.map((v, i) => v + q[i]);
  const side = a > b + e ? s.y : s.x;
  const squares = [...s.squares, { at: at0, side }];
  if (Math.abs(a - b) < e) return { x: [0, 0], y: [0, 0], at: at0, squares };
  return a > b ? { x: less(s.x, s.y), y: s.y, at: [more(at0[0], s.y), at0[1]], squares } : { x: s.x, y: less(s.y, s.x), at: [at0[0], more(at0[1], s.x)], squares };
};
export const length = size;
/** The mad length: f(1) = 1 and f(w) = other. */
export const mad = ([m, n], other) => m + n * other;

// ---- grid: the short pair is g1, g2; a pair is given by whole coordinates in it
export const G = [[40, 10], [-10, 40]];
export const LONG = [[3, 2], [5, 3]];
export const place = ([a, b]) => [a * G[0][0] + b * G[1][0], a * G[0][1] + b * G[1][1]];
export const det = ([a, b], [c, d]) => a * d - b * c;
/** The coordinates of a point of the plane in the pair v, w. */
export const names = (v, w, p) => [det(p, w) / det(v, w), det(v, p) / det(v, w)];
/** Rounding in a pair given by whole coordinates: the place of the grid, in the short pair. */
export const rounded = ([v, w], p) => {
  const [x, y] = names(place(v), place(w), p).map(Math.round);
  return [x * v[0] + y * w[0], x * v[1] + y * w[1]];
};
export const far = (g, p) => {
  const q = place(g);
  return Math.hypot(q[0] - p[0], q[1] - p[1]);
};
/** The nearest place, by trying all places near by. */
export const nearest = (p) => {
  const [a, b] = rounded([[1, 0], [0, 1]], p);
  let best = [a, b];
  for (let i = -2; i <= 2; i++) for (let j = -2; j <= 2; j++) if (far([a + i, b + j], p) < far(best, p) - 1e-9) best = [a + i, b + j];
  return best;
};

// ---- hands
export const hands = {
  round: { name: "Turn both round", goal: [[-1, 0], [0, -1]] },
  slant: { name: "A slanting pair", goal: [[-1, 1], [-1.2, -0.4]] },
  swap: { name: "Exchange them", goal: [[0, 1], [1, 0]] },
};
/** The signed area, and the sine of the angle between the two. */
export const area = (a, b) => det(a, b);
export const near = (a, b, goal, e = 0.14) => [a, b].every((p, i) => Math.hypot(p[0] - goal[i][0], p[1] - goal[i][1]) < e);

// ---- stays: what a change of basis does to measured things
/** The figure in names: a right angle at C with the corners A, B; the middle M of AB; a segment parallel to CA, half as long. */
export const figure = { C: [0, 0], A: [2, 0], B: [0, 2], M: [1, 1], D: [1.6, 1.2], E: [2.6, 1.2], pins: [[-2.2, -0.4], [-1.8, 1.8], [-0.6, 1.8], [-0.4, -0.6]] };
export const moved = (v, w, [x, y]) => [x * v[0] + y * w[0], x * v[1] + y * w[1]];
export const measures = (v, w) => {
  const m = (p) => moved(v, w, p), f = figure, sub = (p, q) => [p[0] - q[0], p[1] - q[1]], len = (p) => Math.hypot(...p);
  const C = m(f.C), A = m(f.A), B = m(f.B), M = m(f.M), D = m(f.D), E = m(f.E), a = sub(A, C), b = sub(B, C);
  const cos = (a[0] * b[0] + a[1] * b[1]) / (len(a) * len(b));
  return {
    angle: (Math.acos(Math.max(-1, Math.min(1, cos))) * 180) / Math.PI,
    legs: len(a) / len(b),
    middle: len(sub(M, A)) / len(sub(B, M)),
    parallel: len(sub(E, D)) / len(a),
    areas: Math.abs(det(sub(M, C), a)) / Math.abs(det(a, b)),
  };
};
