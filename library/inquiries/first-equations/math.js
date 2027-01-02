// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
const TAU = 2 * Math.PI;

/** n beetles from the corners of a regular polygon with the side 1, each after the next. The side after the way w. */
export const loss = (n) => 1 - Math.cos(TAU / n);
export const sideAfter = (n, w) => Math.max(0, 1 - loss(n) * w);
/** Where they are when the side is l: the picture has shrunk by l and turned by cot(pi/n)·ln(1/l). */
export function regular(n, l) {
  const r = l / (2 * Math.sin(Math.PI / n)), turn = l > 0 ? Math.log(1 / l) / Math.tan(Math.PI / n) : 0;
  return range(n).map((k) => [r * Math.cos((TAU * k) / n + turn), r * Math.sin((TAU * k) / n + turn)]);
}

/** Ten beetles anywhere. */
export const crowd = [[0.1, 0.2], [1.9, 1.1], [0.5, 1.7], [1.2, 0.1], [1.0, 1.9], [0.0, 1.1], [1.7, 0.3], [0.9, 0.8], [1.8, 1.8], [0.3, 0.6]];
export const perimeter = (p) => p.reduce((s, [x, y], i) => { const [u, v] = p[(i + 1) % p.length]; return s + Math.hypot(u - x, v - y); }, 0);
/** One step of length h for each. Who comes within a step of the prey sits at the same place as it from then on. */
export function step(p, h) {
  const n = p.length, next = p.map(([x, y], i) => {
    for (let j = 1; j < n; j++) { // the next one that is not at the same place
      const [u, v] = p[(i + j) % n], d = Math.hypot(u - x, v - y);
      if (d > 1e-12) return d <= h ? [u, v] : [x + (h * (u - x)) / d, y + (h * (v - y)) / d];
    }
    return [x, y];
  });
  return next;
}
/** The whole hunt: places after k·h, until all are together. Two that were together stay together. */
export function hunt(start, h = 0.002) {
  let p = start, all = [p];
  while (perimeter(p) > 8 * h && all.length < 40000) {
    const q = step(p, h);
    for (let i = 0; i < p.length; i++) { const j = (i + 1) % p.length; if (Math.hypot(q[i][0] - q[j][0], q[i][1] - q[j][1]) < h) q[i] = q[j]; }
    all.push((p = q));
  }
  return all;
}

/** The rope: the pull after the angle a (in full turns), from the pull of the hand. */
export const pull = (hand, mu, turns) => hand * Math.exp(mu * TAU * turns);

/** The lake. */
export const grow = (x, h) => x * (1 - x) - h;
export const rests = (h) => (h > 0.25 ? [] : [(1 - Math.sqrt(1 - 4 * h)) / 2, (1 + Math.sqrt(1 - 4 * h)) / 2]);
/** The stock at the times k·dt, until the time T; an empty lake stays empty. */
export function stock(x, h, T, dt = 0.02) {
  const out = [x], f = (y) => grow(y, h);
  for (let t = 0; t < T - 1e-9; t += dt) {
    if (x > 0) { const a = f(x), b = f(x + (dt * a) / 2), c = f(x + (dt * b) / 2), d = f(x + dt * c); x = Math.max(0, x + (dt * (a + 2 * b + 2 * c + d)) / 6); }
    out.push(x);
  }
  return out;
}
export const passage = (eps) => (2 / Math.sqrt(eps)) * Math.atan(1 / (2 * Math.sqrt(eps)));

/** Sharks and fish with a = b = c = d = 1, the fishing e and the crowding k. States at the times i·dt. */
export function sea(x, y, e, T, dt = 0.01, k = 0) {
  const f = (x, y) => [x * (1 - e - y - k * x), y * (x - 1 - e)], out = [[x, y]];
  for (let i = 0; i < Math.round(T / dt); i++) {
    const a = f(x, y), b = f(x + (dt * a[0]) / 2, y + (dt * a[1]) / 2), c = f(x + (dt * b[0]) / 2, y + (dt * b[1]) / 2), d = f(x + dt * c[0], y + dt * c[1]);
    x += (dt * (a[0] + 2 * b[0] + 2 * c[0] + d[0])) / 6; y += (dt * (a[1] + 2 * b[1] + 2 * c[1] + d[1])) / 6;
    out.push([x, y]);
  }
  return out;
}
export const keeps = (x, y, e = 0) => x - (1 + e) * Math.log(x) + y - (1 - e) * Math.log(y);
/** The time of one round, from a beginning on the line y = 1 - e with x < 1 + e or x > 1 + e. */
export function round(x0, e, dt = 0.005) {
  const s = sea(x0, 1 - e, e, 60, dt), q = 1 - e, side = Math.sign(x0 - 1 - e);
  for (let i = 2; i < s.length; i++) if (s[i][1] !== q && (s[i - 1][1] - q) * (s[i][1] - q) <= 0 && Math.sign(s[i][0] - 1 - e) === side && i > 20) return i * dt;
  return Infinity;
}

/** x' = x² - t from x(0). Goes on until it leaves the lane between √t and √(t+1), or a little longer for the picture. */
export function ridge(x, T, dt = 0.001) {
  const f = (t, x) => x * x - t, pts = [[0, x]];
  let t = 0, left = null, way = 0;
  while (t < T - 1e-9 && x < 6 && x > -6) {
    const a = f(t, x), b = f(t + dt / 2, x + (dt * a) / 2), c = f(t + dt / 2, x + (dt * b) / 2), d = f(t + dt, x + dt * c);
    x += (dt * (a + 2 * b + 2 * c + d)) / 6; t += dt;
    pts.push([t, x]);
    if (!way && x > Math.sqrt(t + 1)) (way = 1), (left = t);
    if (!way && x < Math.sqrt(t)) (way = -1), (left = t);
  }
  return { pts, left, way };
}
export const ridgeStart = 0.7290111329472269;

/** The road for a wheel with n straight sides at the distance 1 from the axle. */
export const half = (n) => Math.asinh(Math.tan(Math.PI / n));
export const road = (n, x) => { const w = half(n), u = ((((x + w) % (2 * w)) + 2 * w) % (2 * w)) - w; return Math.cosh(u); };
/** How far the wheel has turned when the axle is at x. */
export const turned = (n, x) => { const w = half(n), k = Math.floor((x + w) / (2 * w)); return (TAU / n) * k + Math.atan(Math.sinh(x - 2 * w * k)); };
/** The corners of the wheel when the axle is at (x, 0); depth counted downwards. The wheel rolls to the right. */
export const corners = (n, x) => range(n).map((k) => { const a = (TAU * (k + 0.5)) / n - turned(n, x), r = 1 / Math.cos(Math.PI / n); return [x + r * Math.sin(a), r * Math.cos(a)]; });

/** The duck circles at the radius p until the fox is opposite, then swims straight out. Fox 4 times as fast, at the angle 0 at the start, always running away from her. */
export function escape(p) {
  const gain = 1 / p - 4;
  if (gain <= 0) return { opposite: false };
  const t1 = Math.PI / gain, t2 = 1 - p;
  return { opposite: true, t1, duck: t2, fox: Math.PI / 4, safe: t2 < Math.PI / 4 };
}

/** The share that stays well in the end. */
export function spared(R) { let s = 0.01; for (let i = 0; i < 500; i++) s = Math.exp(-R * (1 - s)); return s; }
