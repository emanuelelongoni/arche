// The mathematics of the pieces.

// Dogs at the corners of a polygon: each goes the part e of the way to the next
export const polygon = (n) => Array.from({ length: n }, (_, j) => [Math.cos((2 * Math.PI * (j + 0.5)) / n), Math.sin((2 * Math.PI * (j + 0.5)) / n)]);
export const chase = (z, e) => z.map(([x, y], j) => { const [u, v] = z[(j + 1) % z.length]; return [x + e * (u - x), y + e * (v - y)]; });
export const side = (z) => Math.hypot(z[1][0] - z[0][0], z[1][1] - z[0][1]);

// The circle on the screen
export const both = ([x, y], e) => [x - e * y, y + e * x];
export const inTurn = ([x, y], e) => { const X = x - e * y; return [X, y + e * X]; };

// The exponential of t times the table with 1, 2, 3, ... below the diagonal
const binom = (i, j) => { let r = 1; for (let k = 0; k < j; k++) r = (r * (i - k)) / (k + 1); return r; };
export const pascal = (t, m) => Array.from({ length: m }, (_, i) => Array.from({ length: m }, (_, j) => (j > i ? 0 : binom(i, j) * t ** (i - j))));

// The chair: place and angle
export const roll = ([x, y, a], d) => [x + d * Math.cos(a), y + d * Math.sin(a), a];
export const turn = ([x, y, a], b) => [x, y, a + b];

// The saddle: (place, speed) after the time t, pushed away or pulled back
export const push = ([x, v], t) => [x * Math.cosh(t) + v * Math.sinh(t), x * Math.sinh(t) + v * Math.cosh(t)];
export const pull = ([x, v], t) => [x * Math.cos(t) + v * Math.sin(t), v * Math.cos(t) - x * Math.sin(t)];
/** The way of the ball for a number of turns of the saddle, until it is further away than r. */
export function ride(a, turns, r) {
  let X = [0.16, 0], Y = [0.1, 0]; const way = [[X[0], Y[0]]], k = 24;
  for (let i = 0; i < turns; i++) for (let j = 0; j < k; j++) {
    const even = i % 2 === 0;
    (X = (even ? push : pull)(X, a / k)), (Y = (even ? pull : push)(Y, a / k)), way.push([X[0], Y[0]]);
    if (Math.hypot(X[0], Y[0]) > r) return { way, turns: i, lost: true };
  }
  return { way, turns, lost: false };
}

// Two counts: the rates that lead to (a, b), or null
export const rates = (a, b) => { const c = a + b; if (c >= 1) return null; if (c === 0) return [0, 0]; const s = -Math.log(1 - c); return [(a * s) / c, (b * s) / c]; };

// Heat in a rod whose ends are kept at 0
const at = (u, j) => u[j] ?? 0;
export const forward = (u, r) => u.map((x, j) => x + r * (at(u, j - 1) - 2 * x + at(u, j + 1)));
export function backward(u, r) { // solve (1 - rA) w = u
  const n = u.length, c = [], d = [];
  for (let j = 0; j < n; j++) { const q = 1 + 2 * r + (j ? r * c[j - 1] : 0); c.push(-r / q), d.push((u[j] + (j ? r * d[j - 1] : 0)) / q); }
  const w = Array(n); for (let j = n - 1; j >= 0; j--) w[j] = d[j] - (j < n - 1 ? c[j] * w[j + 1] : 0);
  return w;
}
