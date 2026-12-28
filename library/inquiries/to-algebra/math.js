// The mathematics of the pieces.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const sum = (a) => a.reduce((s, v) => s + v, 0);
const PI = Math.PI;

// Rooms: lists, multiplied like polynomials, the first n numbers.
export const times = (k, u, n = k.length + u.length - 1) => range(n).map((i) => sum(range(i + 1).map((j) => (k[i - j] ?? 0) * (u[j] ?? 0))));
export const undoing = (k, n) => { const h = []; for (let i = 0; i < n; i++) h.push(((i === 0 ? 1 : 0) - sum(range(i).map((j) => h[j] * (k[i - j] ?? 0)))) / k[0]); return h; };

// A melody, one echo of the strength c one step later, recorded with errors of at most 0.05, always the same ones.
export const melody = [3, 1, 2, 4, 3, 0, 2, 5, 4, 2, 1, 3, 0, 1, 4, 2, 3, 5, 1, 2, 4, 1, 3, 2];
export const errors = range(25).map((i) => 0.05 * Math.cos(3 + 7.3 * i * i));
export const heard = (c) => times([1, c], melody).map((v, i) => v + errors[i]);
export function fromStart(v, c) { const u = []; range(v.length - 1).forEach((n) => u.push(v[n] - c * (u[n - 1] ?? 0))); return u; }
export function fromEnd(v, c) { const u = Array(v.length).fill(0); for (let n = v.length - 2; n >= 0; n--) u[n] = (v[n + 1] - u[n + 1]) / c; return u.slice(0, -1); }

// The swing x'' + 2c x' + x = g
export const tap = (c, t) => { const w = Math.sqrt(1 - c * c); return t < 0 ? 0 : (Math.exp(-c * t) * Math.sin(w * t)) / w; };
export const pushes = { short: (t) => (t < 2 ? 1 : 0), wave: (t) => 1.2 * Math.sin(0.7 * t), ramp: (t) => (t < 6 ? t / 6 : 0) };
export const answer = (c, g, t, n = 400) => { const h = t / n; return t <= 0 ? 0 : h * sum(range(n).map((i) => tap(c, t - (i + 0.5) * h) * g((i + 0.5) * h))); };
// g on [0, end] cut into m taps, each in the middle of its piece
export const tapped = (c, g, end, m) => range(m).map((i) => { const s = ((i + 0.5) * end) / m, k = 40; return [s, sum(range(k).map((j) => g(((i + (j + 0.5) / k) * end) / m))) * (end / m / k)]; });
export const fromTaps = (c, taps, t) => sum(taps.map(([s, a]) => a * tap(c, t - s)));
export const tone = (c, v) => { const a = 1 - v * v, b = 2 * c * v; return [1 / Math.hypot(a, b), Math.atan2(b, a)]; };
export const bound = (c) => { const q = Math.exp((-c * PI) / Math.sqrt(1 - c * c)); return (1 + q) / (1 - q); };
// Motions under pushes of size at most 1, step by step
export function driven(c, g, end, n = 4000) {
  let x = 0, v = 0;
  const h = end / n, out = [0], f = (x, v, t) => g(t) - 2 * c * v - x;
  for (let i = 0; i < n; i++) {
    const t = (i + 0.5) * h, a1 = f(x, v, t), a2 = f(x + (h / 2) * v, v + (h / 2) * a1, t), a3 = f(x + (h / 2) * (v + (h / 2) * a1), v + (h / 2) * a2, t), a4 = f(x + h * (v + (h / 2) * a2), v + h * a3, t);
    x += h * v + ((h * h) / 6) * (a1 + a2 + a3);
    v += (h / 6) * (a1 + 2 * a2 + 2 * a3 + a4);
    out.push(x);
  }
  return out;
}
export const worst = (c, end) => (t) => Math.sign(Math.sin(Math.sqrt(1 - c * c) * (end - t))) || 1;

// Prices: streams, and their totals out of the prices at 1, ..., n
export const streams = {
  two: (t) => (t > 0.3 && t < 0.6 ? 2 : t > 1.4 && t < 1.8 ? 1.5 : 0),
  late: (t) => t * t * Math.exp(-2 * t) * 2,
  early: (t) => 1.5 * Math.exp(-1.5 * t),
};
const END = 12, STEPS = 2400, TIMES = range(STEPS).map((i) => ((i + 0.5) * END) / STEPS);
export const price = (f, p) => (END / STEPS) * sum(TIMES.map((t) => f(t) * Math.exp(-p * t)));
export const paid = (f, T, n = 8000) => (T / n) * sum(range(n).map((i) => f(((i + 0.5) * T) / n)));
export const choose = (n, k) => { let c = 1; for (let i = 0; i < k; i++) c = (c * (n - i)) / (i + 1); return Math.round(c); };
export const least = (n, T) => Math.max(1, Math.ceil(n * Math.exp(-T) - 1e-12));
// chance of at least J wins with n tickets that win with the chance x
export const atLeast = (n, J, x) => { let l = n * Math.log(1 - x), s = 0; for (let j = 0; j < J; j++) { s += Math.exp(l); l += Math.log((n - j) / (j + 1)) + Math.log(x / (1 - x)); } return Math.max(0, 1 - s); };
// the factor of F(i) in the sum of all A(n, j) with j >= J
export const factor = (n, J, i) => (i < J ? 0 : choose(n, i) * sum(range(i - J + 1).map((k) => ((i - J - k) % 2 ? -1 : 1) * choose(i, J + k))));
export const mixed = (f, n, J) => (END / STEPS) * sum(TIMES.map((t) => f(t) * atLeast(n, J, Math.exp(-t))));

// Tracks y = (s / L)^(1/b), so s = L y^b, with gravity 1 and height 1 at s = L
export const L = 3.2;
export const height = (b, s) => (Math.abs(s) / L) ** (1 / b);
export function run(b, h, dt = 0.002) {
  let s = L * h ** b, v = 0, t = 0;
  const out = [s], slope = (s) => ((1 / b) * Math.max(s, 0) ** (1 / b - 1)) / L ** (1 / b);
  while (s > 0 && t < 40) { const a = -slope(s), m = s + v * (dt / 2) + a * dt * dt / 8, a2 = -slope(m); s += v * dt + a2 * dt * dt / 2; v += a2 * dt; t += dt; out.push(Math.max(0, s)); }
  return out;
}
export const track = (b, n = 200) => { let x = 0; const p = [[0, 0]]; for (let i = 0; i < n; i++) { const s0 = (i * L) / n, s1 = ((i + 1) * L) / n, y0 = height(b, s0), y1 = height(b, s1); x += Math.sqrt(Math.max(0, (s1 - s0) ** 2 - (y1 - y0) ** 2)); p.push([x, y1]); } return p; };
