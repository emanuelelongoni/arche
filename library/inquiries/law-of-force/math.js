// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const TAU = 2 * Math.PI;
export const rungeKutta = (f, s, dt) => {
  const add = (a, b, h) => a.map((v, i) => v + h * b[i]), a = f(s), b = f(add(s, a, dt / 2)), c = f(add(s, b, dt / 2)), d = f(add(s, c, dt));
  return s.map((v, i) => v + (dt * (a[i] + 2 * b[i] + 2 * c[i] + d[i])) / 6);
};

/** Sparks from 0 with the speed u under the constant g, seen from the side. */
export const thrown = (a, t, u = 1, g = 1) => [t * u * Math.cos(a), t * u * Math.sin(a) - (g * t * t) / 2];
export const ceiling = (r, u = 1, g = 1) => (u * u) / (2 * g) - (g * r * r) / (2 * u * u);

/** x'' = kx for k = -1, 0, 1, from the place p with the velocity v. */
export const C = (k, t) => (k < 0 ? Math.cos(t) : k > 0 ? Math.cosh(t) : 1);
export const D = (k, t) => (k < 0 ? Math.sin(t) : k > 0 ? Math.sinh(t) : t);
export const linear = (k, p, v, t) => p.map((a, i) => a * C(k, t) + v[i] * D(k, t));

/** Gravity towards 0 with mu = 1, from the place (1, 0), speed u in the direction a. The place at the time t, by Kepler's equation. */
export const axis = (u) => 1 / (2 - u * u);
export function orbit(u, a, t) {
  const p = [1, 0], v = [u * Math.cos(a), u * Math.sin(a)], A = axis(u), n = A ** -1.5, ec = 1 - 1 / A, es = (p[0] * v[0]) / Math.sqrt(A), M = n * t;
  // change E of the eccentric angle: M = E - ec sin E + es (1 - cos E); the right side grows with E
  let lo = M - 3, hi = M + 3;
  for (let i = 0; i < 60; i++) { const E = (lo + hi) / 2; if (E - ec * Math.sin(E) + es * (1 - Math.cos(E)) < M) lo = E; else hi = E; }
  const E = (lo + hi) / 2, f = 1 - A * (1 - Math.cos(E)), g = t - (E - Math.sin(E)) / n;
  return [f * p[0] + g * v[0], g * v[1]];
}
/** The smallest distance from the centre on this orbit. */
export const nearest = (u, a) => { const A = axis(u), l = u * Math.sin(a); return A * (1 - Math.sqrt(Math.max(0, 1 - (l * l) / A))); };

/** The tilted valley x = s + k s²/2, U = s²/2: the ball at the time t, let go at s = amp. */
export function tilted(k, amp, t) {
  // s = amp sin φ, time = φ + k amp (1 - cos φ) counted from φ = 0; it starts at φ = π/2
  const time = (f) => f + k * amp * (1 - Math.cos(f)), goal = t + time(Math.PI / 2);
  let lo = goal - 3, hi = goal + 3;
  for (let i = 0; i < 60; i++) { const m = (lo + hi) / 2; if (time(m) < goal) lo = m; else hi = m; }
  const s = amp * Math.sin((lo + hi) / 2);
  return [s + (k * s * s) / 2, (s * s) / 2];
}

/** v' = Jv + (f, 0) with J to the left, from 0 with the velocity w. */
export function drifting(w, f, t) {
  const d = [0, f], [a, b] = [w[0] - d[0], w[1] - d[1]];
  return [d[0] * t + a * Math.sin(t) + b * (Math.cos(t) - 1), d[1] * t + a * (1 - Math.cos(t)) + b * Math.sin(t)];
}

/** Forces for the cloud. */
export const forces = { none: () => 0, constant: () => -0.3, spring: (x) => -x, pendulum: (x) => -Math.sin(x), friction: (x, v) => -Math.sin(x) - 0.25 * v };
export const pendulumStep = (name, s, dt) => rungeKutta(([x, v]) => [v, forces[name](x, v)], s, dt);
export const area = (p) => Math.abs(p.reduce((s, [x, y], i) => { const [a, b] = p[(i + 1) % p.length]; return s + x * b - a * y; }, 0)) / 2;
/** The edge of a square of beginnings with the side 2h around c. */
export const edge = (c, h, n) => range(4).flatMap((k) => range(n).map((i) => { const r = -1 + (2 * i) / n, [x, y] = [[r, -1], [1, r], [-r, 1], [-1, -r]][k]; return [c[0] + h * x, c[1] + h * y]; }));

/** The spanner seen from a station on a circle: [ahead, above] in metres after t seconds, for a slow throw. */
export const ROUND = 5560;
export function spanner(ahead, up, t) {
  const n = TAU / ROUND, q = n * t;
  return [((2 * up) / n) * (Math.cos(q) - 1) + (ahead / n) * (4 * Math.sin(q) - 3 * q), (up / n) * Math.sin(q) + ((2 * ahead) / n) * (1 - Math.cos(q))];
}
