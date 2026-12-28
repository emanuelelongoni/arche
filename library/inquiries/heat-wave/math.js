// The mathematics of the pieces.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const sum = (a) => a.reduce((s, v) => s + v, 0);
const PI = Math.PI, mod = (a, n) => ((a % n) + n) % n;

// The string between 0 and 1, plucked at a by the height 1, with speed 1. `ends` continues it beyond the walls.
export const triangle = (a, x) => (x <= a ? x / a : (1 - x) / (1 - a));
export const ends = (f) => (s) => { const r = mod(s, 2); return r <= 1 ? f(r) : -f(2 - r); };
export const plucked = (a) => ends((x) => triangle(a, x));
export const strung = (F, x, t) => (F(x + t) + F(x - t)) / 2;
// What a finger at 1/m leaves: the mean of m shifts by 2/m.
export const fingered = (F, m) => (s) => sum(range(m).map((k) => F(s + (2 * k) / m))) / m;

// A push 1 in the ball of radius 1 around 0, heard at the distance d > 1 at the time t, on a line, in a plane, in space.
export const heardLine = (d, t) => Math.max(0, Math.min(1, d + t) - Math.max(-1, d - t)) / 2;
export const heardSpace = (d, t) => (Math.abs(t - d) >= 1 ? 0 : (1 - (t - d) ** 2) / (4 * d));
export function heardPlane(d, t, n = 400) {
  // circles of radius r around the listener meet the disc in an arc of angle 2 phi(r); r = t sin(v) removes the root
  const lo = Math.asin(Math.min(1, (d - 1) / t)), hi = Math.asin(Math.min(1, (d + 1) / t));
  if (t <= d - 1 || hi <= lo) return 0;
  const h = (hi - lo) / n;
  return sum(range(n).map((i) => { const v = lo + (i + 0.5) * h, r = t * Math.sin(v); return r * Math.acos(Math.max(-1, Math.min(1, (r * r + d * d - 1) / (2 * r * d)))); })) * h / PI;
}

// Heat
export const bell = (x, t) => Math.exp((-x * x) / (4 * t)) / Math.sqrt(4 * PI * t);
export const one = bell;
export const two = (x, t) => (bell(x - 1, t) + bell(x + 1, t)) / 2;

// A rod of length 1 with its ends on ice: shares of the tones, and what a thermometer with a given step can bring back.
export const N = 200;
export const starts = {
  hill: (x) => 100 * Math.sin(PI * x) ** 2,
  two: (x) => 100 * (Math.exp(-((x - 0.3) ** 2) / 0.004) + 0.6 * Math.exp(-((x - 0.7) ** 2) / 0.004)),
  step: (x) => (x > 0.2 && x < 0.55 ? 100 : 0),
};
export const shares = (f, m) => range(m).map((k) => (2 / N) * sum(range(N - 1).map((i) => f[i + 1] * Math.sin(((k + 1) * PI * (i + 1)) / N))));
export const fromShares = (b, t) => range(N + 1).map((i) => sum(b.map((v, k) => v * Math.exp(-(((k + 1) * PI) ** 2) * t) * Math.sin(((k + 1) * PI * i) / N))));
export const start = (kind) => range(N + 1).map((i) => (i === 0 || i === N ? 0 : starts[kind](i / N)));
export const read = (u, step) => u.map((v) => step * Math.round(v / step));
export const back = (u, t, waves) => fromShares(shares(u, waves), -t);

// A round plate, 100 degrees on the arc from a to b (angles), seen from the point z inside.
export const behind = ([x, y], w) => { const p = Math.cos(w), q = Math.sin(w), dx = x - p, dy = y - q, k = (-2 * (p * dx + q * dy)) / (dx * dx + dy * dy); return Math.atan2(q + k * dy, p + k * dx); };
export const arc = (a, b) => mod(b - a, 2 * PI);
export const plateHeat = (z, a, b) => (100 * arc(behind(z, a), behind(z, b))) / (2 * PI);
export const poisson = (z, a, b, n = 4000) => { const L = arc(a, b), r2 = z[0] ** 2 + z[1] ** 2; return (100 / (2 * PI)) * (L / n) * sum(range(n).map((i) => { const w = a + ((i + 0.5) * L) / n; return (1 - r2) / ((z[0] - Math.cos(w)) ** 2 + (z[1] - Math.sin(w)) ** 2); })); };

// The two films: values that move with their own speed.
export const film1 = (x, t) => (x < 0.5 + t / 2 ? 1 : 0);
export const film2 = (x, t) => (t >= 1 ? film1(x, t) : x <= t ? 1 : x >= 1 ? 0 : (1 - x) / (1 - t));
// With friction e, by the formula of Cole and Hopf. S is the start summed up from 0.
const S1 = (y) => Math.min(y, 0.5), S2 = (y) => (y <= 0 ? y : y >= 1 ? 0.5 : y - (y * y) / 2);
export function rubbed(which, x, t, e, n = 1200) {
  const S = which === 1 ? S1 : S2, w = 9 * Math.sqrt(2 * e * t), lo = x - t - w, hi = x + w, q = range(n + 1).map((i) => lo + ((hi - lo) * i) / n), p = q.map((y) => (x - y) ** 2 / (4 * e * t) + S(y) / (2 * e)), m = Math.min(...p), k = p.map((v) => Math.exp(m - v));
  return sum(k.map((v, i) => (v * (x - q[i])) / t)) / sum(k);
}
export const wave = (x, t, e) => 1 / (1 + Math.exp((x - t / 2) / (2 * e)));
