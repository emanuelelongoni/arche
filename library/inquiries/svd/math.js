// The numbers behind the pieces of "Quick here, strong there".
const { sqrt, abs, cos, sin, atan2, hypot, PI, max } = Math;

/** The two half axes of the table (a b; c d), and the direction of the longer one. */
export const axes = (a, b, c, d) => {
  const S = a * a + b * b + c * c + d * d, D = abs(a * d - b * c), plus = sqrt(S + 2 * D), minus = sqrt(max(0, S - 2 * D));
  return { s: [(plus + minus) / 2, (plus - minus) / 2], tilt: 0.5 * atan2(2 * (a * c + b * d), a * a + b * b - c * c - d * d) };
};
export const rad = (d) => (d * PI) / 180;

/** The arm: the upper arm has the length √2, the forearm 1, and beta is the angle at the elbow. */
export const UPPER = sqrt(2), LEAN = rad(60);
export const arm = (beta) => {
  const e = [UPPER * cos(LEAN), UPPER * sin(LEAN)], w = LEAN - PI + beta, f = [cos(w), sin(w)], h = [e[0] + f[0], e[1] + f[1]];
  return { elbow: e, hand: h, ...axes(-h[1], -f[1], h[0], f[0]) };
};

/** Two wheels: the arms p (turns to the left, begins at 0) and q (to the right, begins at the angle b). */
export const pen = (p, q, b, t) => [p * cos(t) + q * cos(b - t), p * sin(t) + q * sin(b - t)];
export const goal = { half: [5, 2], tilt: rad(35) };
export const hit = (p, q, b) => abs(p + q - 5) < 0.01 && abs(abs(p - q) - 2) < 0.01 && abs(b / 2 - goal.tilt) < 0.01;

/** Towers, and what they say about a ship: the largest and the smallest error for the error 1 in the measurement. */
export const towers = [[220, 110], [480, 110], [350, 350]];
export const errors = (ship, n) => {
  const E = towers.slice(0, n).map(([x, y]) => { const d = hypot(ship[0] - x, ship[1] - y) || 1; return [(ship[0] - x) / d, (ship[1] - y) / d]; });
  const g = (i, j) => E.reduce((a, e) => a + e[i] * e[j], 0), [A, B, C] = [g(0, 0), g(0, 1), g(1, 1)];
  const m = (A + C) / 2, r = hypot((A - C) / 2, B), tilt = 0.5 * atan2(2 * B, A - C);
  return { s: [sqrt(m + r), sqrt(max(0, m - r))], tilt };
};

/** Two copies of a constellation, as complex numbers with the centre of gravity at zero. */
const centred = (l) => { const c = [0, 1].map((i) => l.reduce((a, p) => a + p[i], 0) / l.length); return l.map((p) => [p[0] - c[0], p[1] - c[1]]); };
export const first = centred([[-2.4, 0.9], [-1.1, -0.7], [0.1, 0.6], [1.3, -0.8], [2.2, 1.5]]);
export const second = centred([[2.3, -1.5], [-0.1, -1.2], [0.6, 0.6], [-1.5, 0.3], [-0.1, 2.8]]);
export const laid = (turn, over) => first.map(([x, y]) => { const v = over ? -y : y; return [cos(turn) * x - sin(turn) * v, sin(turn) * x + cos(turn) * v]; });
export const misfit = (turn, over) => laid(turn, over).reduce((a, [x, y], i) => a + (x - second[i][0]) ** 2 + (y - second[i][1]) ** 2, 0);
/** The table of the map Mx = sum of (a_i . x) b_i. */
export const table = () => [0, 1].flatMap((i) => [0, 1].map((j) => first.reduce((a, p, k) => a + second[k][i] * p[j], 0)));

/** The pond. */
export const pond = (c, days) => { const l = [[0, 1]]; for (let i = 0; i < days; i++) { const [x, y] = l.at(-1); l.push([0.9 * x + c * y, 0.8 * y]); } return l; };

/** A table of signs in which any two rows agree in half of the places. */
export const N = 8;
const ROW = [5, 2, 7, 0, 3, 6, 1, 4], COL = [3, 6, 0, 5, 1, 7, 4, 2], FLIP = [1, -1, 1, 1, -1, -1, 1, -1], FLOP = [1, 1, -1, 1, -1, 1, -1, -1];
const ones = (n) => { let c = 0; for (; n; n >>= 1) c += n & 1; return c; };
export const signs = ROW.map((r, i) => COL.map((c, j) => (ones(r & c) % 2 ? -1 : 1) * FLIP[i] * FLOP[j]));
export const part = (rows, cols) => rows.reduce((a, i) => a + cols.reduce((b, j) => b + signs[i][j], 0), 0);

/** The game with four arrows, given by their angles: x1, x2, y1, y2. */
export const products = ([x1, x2, y1, y2]) => [cos(x1 - y1), cos(x1 - y2), cos(x2 - y1), -cos(x2 - y2)];
export const total = (a) => products(a).reduce((x, y) => x + y, 0);
