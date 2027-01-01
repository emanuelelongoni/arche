// What the pieces calculate and check.mjs tests.
export const PHI = (1 + Math.sqrt(5)) / 2;
export const binom = (n, k) => { let b = 1; for (let i = 1; i <= k; i++) b = (b * (n - k + i)) / i; return Math.round(b); };
/** The value at t of the polynomial through the points (1, x[0]), (2, x[1]), ... */
export const through = (x, t) => x.reduce((s, y, i) => s + y * x.reduce((p, _, j) => (j === i ? p : (p * (t - j - 1)) / (i - j)), 1), 0);
/** The factors of the forecast for the day after the last. */
export const factors = (n) => Array.from({ length: n }, (_, i) => (-1) ** (n - 1 - i) * binom(n, i));

// ---- the room
export const W = 6, H = 4;
const corners = [[0, 0], [W, 0], [W, H], [0, H]], parts = [12, 8, 12, 8];
export const patches = corners.flatMap(([x, y], s) => {
  const [u, v] = corners[(s + 1) % 4], n = parts[s];
  return Array.from({ length: n }, (_, i) => ({ wall: s, a: [x + ((u - x) * i) / n, y + ((v - y) * i) / n], b: [x + ((u - x) * (i + 1)) / n, y + ((v - y) * (i + 1)) / n] }));
});
const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const long = (p) => dist(p.a, p.b);
/** The share of what leaves i that arrives at j: crossed strings less uncrossed strings. */
export const shape = patches.map((p) => patches.map((q) => (p.wall === q.wall ? 0 : Math.max(0, (dist(p.a, q.a) + dist(p.b, q.b) - dist(p.a, q.b) - dist(p.b, q.a)) / (2 * long(p))))));
export const angle = (o, p) => { const a = Math.atan2(p.a[1] - o[1], p.a[0] - o[0]), b = Math.atan2(p.b[1] - o[1], p.b[0] - o[0]); let d = Math.abs(a - b); return d > Math.PI ? 2 * Math.PI - d : d; };
export const direct = (lamp, rho) => patches.map((p) => (rho * angle(lamp, p)) / (2 * Math.PI * long(p)));
export const bounce = (b, rho) => shape.map((row) => rho * row.reduce((s, f, j) => s + f * b[j], 0));
/** The light of the patches after k reflections more. */
export const echo = (lamp, rho, k) => { let e = direct(lamp, rho), s = [...e]; for (let i = 0; i < k; i++) (e = bounce(e, rho)), (s = s.map((v, j) => v + e[j])); return s; };

// ---- two machines
export const A = [[0.5, 2], [0, 0.5]], B = [[0.5, 0], [2, 0.5]];
export const act = (m, [x, y]) => [m[0][0] * x + m[0][1] * y, m[1][0] * x + m[1][1] * y];
export const mul = (a, b) => a.map((r) => b[0].map((_, j) => r.reduce((s, v, k) => s + v * b[k][j], 0)));
/** The norm of a real 2x2 table for the ordinary length. */
export const norm2 = ([[a, b], [c, d]]) => Math.sqrt((a * a + b * b + c * c + d * d + Math.sqrt(Math.max(0, (a * a + b * b + c * c + d * d) ** 2 - 4 * (a * d - b * c) ** 2))) / 2);

// ---- slope and multiplication on polynomials of degree below n
export const corner = (n) => {
  const zero = () => Array.from({ length: n }, () => Array(n).fill(0)), P = zero(), Q = zero();
  for (let k = 1; k < n; k++) (P[k - 1][k] = k), (Q[k][k - 1] = 1);
  const a = mul(P, Q), b = mul(Q, P);
  return a.map((r, i) => r.map((v, j) => v - b[i][j]));
};

// ---- averaging rules; k and n begin with 1
export const N = 400;
export const rules = {
  mean: { name: "The mean of all so far", m: (n, k) => (k <= n ? 1 / n : 0) },
  late: { name: "The mean of the later half", m: (n, k) => { const h = Math.ceil(n / 2); return k <= n && k > n - h ? 1 / h : 0; } },
  first: { name: "The mean of the first and the last", m: (n, k) => (n === 1 ? (k === 1 ? 1 : 0) : k === 1 || k === n ? 0.5 : 0) },
  wild: { name: "The last one and waves", m: (n, k) => { const e = 2 * Math.floor(n / 2); return (k === n ? 1 : 0) + (k <= e ? (-1) ** k / Math.sqrt(n) : 0); } },
};
const sign = (v) => (v < 0 ? -1 : 1);
export const lists = {
  jump: { name: "$1, 0, 1, 0, \\dots$", x: (k) => k % 2 },
  calm: { name: "$1 + \\frac1k$", x: (k) => 1 + 1 / k },
  enemy: { name: "The enemy's list, with the limit $0$", x: (k, rule) => (k === N ? 1 : sign(rules[rule].m(N, k))) / k ** 0.25 },
};
export const apply = (rule, x) => x.map((_, i) => { let s = 0; for (let k = 1; k <= i + 1; k++) s += rules[rule].m(i + 1, k) * x[k - 1]; return s; });

// ---- windows
export const LONG = 200000;
const cubes = () => { const x = new Uint8Array(LONG); for (let j = 1; j ** 3 <= LONG; j++) for (let i = 0; i <= j; i++) if (j ** 3 + i <= LONG) x[j ** 3 + i - 1] = 1; return x; };
const make = (f) => () => Uint8Array.from({ length: LONG }, (_, i) => f(i + 1));
export const strings = {
  jump: { name: "$1, 0, 1, 0, \\dots$", make: make((k) => k % 2) },
  golden: { name: "The golden list", make: make((k) => Math.floor((k + 1) / PHI) - Math.floor(k / PHI)) },
  cubes: { name: "Blocks at the cubes", make: cubes },
  halves: { name: "Longer and longer blocks", make: make((k) => (Math.floor(Math.log2(k)) + 1) % 2) },
};
export const windows = (x, n) => {
  let s = 0, lo = n, hi = 0;
  for (let i = 0; i < x.length; i++) {
    s += x[i];
    if (i >= n) s -= x[i - n];
    if (i >= n - 1) (lo = Math.min(lo, s)), (hi = Math.max(hi, s));
  }
  return [lo / n, hi / n];
};

// ---- polynomials of a machine
export const polys = {
  three: { name: "$1 + z - z^2$", a: [1, 1, -1] },
  sum: { name: "$1 + z + z^2 + z^3$", a: [1, 1, 1, 1] },
  odd: { name: "$z^3 - \\frac z2 + \\frac12$", a: [0.5, -0.5, 0, 1] },
  gap: { name: "$z^4 + z - 1$", a: [-1, 1, 0, 0, 1] },
};
export const value = (a, t) => a.reduce(([x, y], c, k) => [x + c * Math.cos(k * t), y + c * Math.sin(k * t)], [0, 0]);
export const top = (a) => { let m = 0; for (let i = 0; i < 7200; i++) m = Math.max(m, Math.hypot(...value(a, (i * Math.PI) / 3600))); return m; };
export const machine = (turn, s) => { const c = Math.cos(turn), d = Math.sin(turn); return [[c, -d * s], [d, c * s]]; };
export const at = (a, T) => { let s = [[0, 0], [0, 0]], p = [[1, 0], [0, 1]]; for (const c of a) (s = s.map((r, i) => r.map((v, j) => v + c * p[i][j]))), (p = mul(p, T)); return s; };
