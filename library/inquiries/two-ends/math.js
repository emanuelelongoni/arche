// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const sum = (l) => l.reduce((a, b) => a + b, 0);

/** Ropes from x = 0 to x = 1: the pull p and the mass per length w. */
export const ropes = {
  even: { p: () => 1, w: () => 1 },
  stair: { p: (x) => 1 / 7 + x, w: () => 1 },
  wild: { p: (x) => 0.2 + 1.3 * Math.sin(5 * x + 0.5) ** 2 + 0.5 * x, w: (x) => 1 + 0.7 * Math.cos(9 * x) },
};
const STEPS = 480;
/** The integral of 1/p from 0 to each of the places i/STEPS, by Simpson. */
const table = new Map();
const resistances = (rope) => {
  if (!table.has(rope)) {
    const f = (x) => 1 / rope.p(x), h = 1 / STEPS, R = [0];
    for (let i = 0; i < STEPS; i++) R.push(R[i] + (h / 6) * (f(i * h) + 4 * f((i + 0.5) * h) + f((i + 1) * h)));
    table.set(rope, R);
  }
  return table.get(rope);
};
export const lower = (rope, x) => {
  const R = resistances(rope), t = Math.min(STEPS - 1e-9, Math.max(0, x * STEPS)), i = Math.floor(t);
  return R[i] + (t - i) * (R[i + 1] - R[i]);
};
/** How far the rope at rest gives way at x for the push 1 at s. */
export const yielding = (rope, x, s) => {
  const R = lower(rope, 1), a = lower(rope, Math.min(x, s)), b = lower(rope, Math.max(x, s));
  return (a * (R - b)) / R;
};

/** The even string, pushed at s in the rhythm omega: how far the place x moves. */
export const driven = (omega, x, s) => (Math.sin(omega * Math.min(x, s)) * Math.sin(omega * (1 - Math.max(x, s)))) / (omega * Math.sin(omega));

/** The shot itself: pu' and u at the places i/STEPS, begun with pu' = 1. */
export const shot = (rope, lambda) => {
  const h = 1 / STEPS, X = [1], Y = [0], f = (x, [a, b]) => [-lambda * rope.w(x) * b, a / rope.p(x)], go = ([a, b], [c, d], s) => [a + s * c, b + s * d];
  let z = [1, 0];
  for (let i = 0; i < STEPS; i++) {
    const x = i * h, a = f(x, z), b = f(x + h / 2, go(z, a, h / 2)), c = f(x + h / 2, go(z, b, h / 2)), d = f(x + h, go(z, c, h));
    z = [0, 1].map((k) => z[k] + (h / 6) * (a[k] + 2 * b[k] + 2 * c[k] + d[k]));
    X.push(z[0]);
    Y.push(z[1]);
  }
  return { X, Y };
};
/** The angle of (pu', u) at the upper end, followed along the shot. */
export const lastAngle = (rope, lambda) => {
  const { X, Y } = shot(rope, lambda);
  let t = 0, last = 0;
  X.forEach((x, i) => {
    const a = Math.atan2(Y[i], x);
    let d = a - last;
    if (d > Math.PI) d -= 2 * Math.PI;
    if (d < -Math.PI) d += 2 * Math.PI;
    t += d;
    last = a;
  });
  return t;
};
const known = new Map();
/** The n-th tone, n = 1, 2, ... */
export const tone = (rope, n) => {
  if (!known.has(rope)) known.set(rope, []);
  const l = known.get(rope);
  if (!l[n]) {
    let lo = n > 1 ? tone(rope, n - 1) : 0, hi = Math.max(1, 2 * lo);
    while (lastAngle(rope, hi) < n * Math.PI) hi *= 2;
    for (let k = 0; k < 44; k++) lastAngle(rope, (lo + hi) / 2) < n * Math.PI ? (lo = (lo + hi) / 2) : (hi = (lo + hi) / 2);
    l[n] = (lo + hi) / 2;
  }
  return l[n];
};
const integral = (g) => sum(g.map((v, i) => v * (i === 0 || i === STEPS ? 1 : i % 2 ? 4 : 2))) / (3 * STEPS);
const shapes = new Map();
/** The shape of the n-th tone at the places i/STEPS, with the integral of w u^2 equal to 1. */
export const shape = (rope, n) => {
  if (!shapes.has(rope)) shapes.set(rope, []);
  const l = shapes.get(rope);
  if (!l[n]) {
    const { Y } = shot(rope, tone(rope, n)), m = Math.sqrt(integral(Y.map((v, i) => v * v * rope.w(i / STEPS))));
    l[n] = Y.map((v) => v / m);
  }
  return l[n];
};
export const PLACES = range(STEPS + 1).map((i) => i / STEPS);
/** The integral of w f g. */
export const product = (rope, f, g) => integral(f.map((v, i) => v * g[i] * rope.w(i / STEPS)));
/** The first n tones of the shape under a push at the place number k. */
export const mixture = (rope, k, n) => {
  const u = range(n).map((i) => shape(rope, i + 1)), c = u.map((v, i) => v[k] / tone(rope, i + 1));
  return PLACES.map((_, j) => sum(u.map((v, i) => c[i] * v[j])));
};
/** Mean yielding of the pushed place: the sum of all 1/lambda. */
export const meanYield = (rope) => integral(PLACES.map((s) => rope.w(s) * yielding(rope, s, s)));

// The chain
export const B = (z) => {
  let s = 0, a = 1;
  for (let k = 1; k < 400; k++) {
    s += a;
    a *= -z / (k * k);
    if (Math.abs(a) < 1e-17 && k * k > z) break;
  }
  return s;
};
/** The first tones of the hanging chain: the zeros of B. */
export const CHAIN = (() => {
  const got = [];
  for (let z = 0; got.length < 12; z += 0.25) {
    if (B(z) * B(z + 0.25) > 0) continue;
    let lo = z, hi = z + 0.25;
    for (let k = 0; k < 60; k++) B(lo) * B((lo + hi) / 2) <= 0 ? (hi = (lo + hi) / 2) : (lo = (lo + hi) / 2);
    got.push((lo + hi) / 2);
  }
  return got;
})();
