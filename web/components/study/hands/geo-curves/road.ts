import type { P } from "../geo-triangle/plane";

const TAU = 2 * Math.PI;
export type P3 = [number, number, number];
/** The road from 0 in the direction 1 whose direction has the angle `angle(s)`, at the places 0, h, 2h, … (Simpson's rule in each step). */
export function road(angle: (s: number) => number, to: number, steps: number): P[] {
  const h = to / steps, out: P[] = [[0, 0]];
  for (let k = 0; k < steps; k++) {
    const [a, b, c] = [angle(k * h), angle((k + 0.5) * h), angle((k + 1) * h)], [x, y] = out[k];
    out.push([x + (h / 6) * (Math.cos(a) + 4 * Math.cos(b) + Math.cos(c)), y + (h / 6) * (Math.sin(a) + 4 * Math.sin(b) + Math.sin(c))]);
  }
  return out;
}
/** The direction of a driver with the record a·cos s + c. */
export const driver = (a: number, c: number) => (s: number) => a * Math.sin(s) + c * s;
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/** The smooth closed curve through an odd number of points, made of waves, with its first two derivatives, at n places. */
export function smooth(points: readonly P[], n = 360) {
  const m = points.length, K = (m - 1) / 2;
  const waves = Array.from({ length: K + 1 }, (_, k) => [0, 1].map((i) => {
    let [a, b] = [0, 0];
    points.forEach((p, j) => { a += p[i] * Math.cos((TAU * k * j) / m); b += p[i] * Math.sin((TAU * k * j) / m); });
    return k ? [(2 * a) / m, (2 * b) / m] : [a / m, 0];
  }));
  return Array.from({ length: n }, (_, j) => {
    const t = (TAU * j) / n, at = [[0, 0], [0, 0], [0, 0]] as [number, number][];
    waves.forEach((w, k) => w.forEach(([a, b], i) => {
      const [c, s] = [Math.cos(k * t), Math.sin(k * t)];
      at[0][i] += a * c + b * s; at[1][i] += k * (b * c - a * s); at[2][i] -= k * k * (a * c + b * s);
    }));
    return at as unknown as [P, P, P];
  });
}
/** Length and turns of a closed road, and its lane at the distance d on the right. */
export function lane(points: readonly P[], d: number, n = 720) {
  const c = smooth(points, n);
  let [length, turn, other] = [0, 0, 0], sharp = false, still = false;
  const line = c.map(([p, v, a]) => {
    const speed = Math.hypot(...v);
    if (speed < 1e-6) { still = true; return p; }
    const k = (v[0] * a[1] - v[1] * a[0]) / speed ** 3;
    length += (speed * TAU) / n; turn += (k * speed) / n; other += (Math.abs(1 + d * k) * speed * TAU) / n;
    if (1 + d * k < 0) sharp = true;
    return [p[0] + (d * v[1]) / speed, p[1] - (d * v[0]) / speed] as P;
  });
  return { middle: c.map((x) => x[0]), line, length, turns: Math.round(turn) + 0, other, sharp, still };
}

/** An oval from its radii 2 + a cos θ + b cos(2θ − w) + e cos 3θ, over one full turn. */
export const radius = (a: number, b: number, w: number, e: number) => (t: number) => 2 + a * Math.cos(t) + b * Math.cos(2 * t - w) + e * Math.cos(3 * t);
export function bent(rho: (t: number) => number, n = 360): P[] {
  const h = TAU / n, out: P[] = [[0, 0]];
  const f = (t: number): P => [rho(t) * Math.cos(t), rho(t) * Math.sin(t)];
  for (let k = 0; k < n; k++) {
    const [u, v, w] = [f(k * h), f((k + 0.5) * h), f((k + 1) * h)], [x, y] = out[k];
    out.push([x + (h / 6) * (u[0] + 4 * v[0] + w[0]), y + (h / 6) * (u[1] + 4 * v[1] + w[1])]);
  }
  return out;
}
/** How often a function on the circle changes from rising to falling or back. */
export function changes(f: (t: number) => number, n = 7200) {
  const up: number[] = [];
  for (let k = 0; k < n; k++) { const d = f((TAU * (k + 1)) / n) - f((TAU * k) / n); if (Math.abs(d) > 1e-12) up.push(Math.sign(d)); }
  return up.filter((s, k) => s !== up[(k + 1) % up.length]).length;
}

/** The border of a roller of width 2 around 0: `n` arcs around the corners of a regular polygon (n odd), or a smooth one with the wave cos nθ. */
export function roller(n: number, arcs: boolean, m = 60): P[] {
  if (!n) return Array.from({ length: 6 * m }, (_, k) => { const t = (TAU * k) / (6 * m); return [Math.cos(t), Math.sin(t)]; });
  if (!arcs) {
    // radius 1 + ε cos nθ, a little less than the greatest possible wave
    const c = bent((t) => 1 + 0.9 * Math.cos(n * t), 6 * m).slice(0, -1);
    const mid: P = [c.reduce((s, p) => s + p[0], 0) / c.length, c.reduce((s, p) => s + p[1], 0) / c.length];
    // the middle by symmetry: the mean of n points that are turned into each other
    const step = (6 * m) / n, z = Number.isInteger(step) ? Array.from({ length: n }, (_, k) => c[k * step]).reduce((s, p) => [s[0] + p[0] / n, s[1] + p[1] / n] as P, [0, 0] as P) : mid;
    return c.map((p) => [p[0] - z[0], p[1] - z[1]]);
  }
  const R = 1 / Math.cos(Math.PI / (2 * n)), corner = (k: number): P => [R * Math.cos((TAU * k) / n), R * Math.sin((TAU * k) / n)];
  const out: P[] = [];
  for (let k = 0; k < n; k++) {
    const z = corner(k), a = (TAU * k) / n + Math.PI;
    for (let j = 0; j < m; j++) { const t = a + (Math.PI / n) * (j / m - 0.5); out.push([z[0] + 2 * Math.cos(t), z[1] + 2 * Math.sin(t)]); }
  }
  return out;
}
export const turned = (p: P, a: number): P => [p[0] * Math.cos(a) - p[1] * Math.sin(a), p[0] * Math.sin(a) + p[1] * Math.cos(a)];
/** The roller turned by −a on the floor y = 0, where it has rolled from the place 0. */
export function rolled(shape: readonly P[], a: number) {
  const now = shape.map((p) => turned(p, -a));
  let low = 0;
  now.forEach((p, k) => { if (p[1] < now[low][1]) low = k; });
  const top = Math.max(...now.map((p) => p[1]));
  return { now: now.map((p) => [p[0], p[1] - now[low][1]] as P), middle: -now[low][1], width: top - now[low][1], touch: now[low][0] };
}

/** The ellipse (2 cos t, sin t): its speed, normal, radius and centre of curvature. */
export function ellipse(t: number) {
  const [c, s] = [Math.cos(t), Math.sin(t)], v = Math.sqrt(4 * s * s + c * c), n: P = [-c / v, (-2 * s) / v], rho = v ** 3 / 2;
  return { at: [2 * c, s] as P, n, rho, centre: [1.5 * c ** 3, -3 * s ** 3] as P };
}
export const inside = (t: number, d: number): P => { const { at, n } = ellipse(t); return [at[0] + d * n[0], at[1] + d * n[1]]; };

export const dot = (a: P3, b: P3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const minus = (a: P3, b: P3): P3 => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
/** The outer angles of a closed polygon in space, in degrees. */
export function bends(ps: readonly P3[]) {
  const d = ps.map((p, i) => minus(ps[(i + 1) % ps.length], p));
  return d.map((v, i) => { const u = d.at(i - 1)!; return (Math.acos(Math.max(-1, Math.min(1, dot(u, v) / Math.sqrt(dot(u, u) * dot(v, v))))) * 180) / Math.PI; });
}
/** The corners that are higher than both neighbours in the direction e. */
export const summits = (ps: readonly P3[], e: P3) => { const h = ps.map((p) => dot(p, e)); return h.flatMap((x, i) => (x > h.at(i - 1)! && x > h[(i + 1) % h.length] ? [i] : [])); };
/** The first k of n directions that are spread evenly over the sphere, taken in a mixed order. */
export const direction = (k: number, n: number): P3 => { const j = (k * 7919) % n, z = 1 - (2 * j + 1) / n, r = Math.sqrt(1 - z * z), a = j * Math.PI * (3 - Math.sqrt(5)); return [r * Math.cos(a), r * Math.sin(a), z]; };
/** Three directions, the last one e, for a drawing with e upwards. */
export function frame(a: number, b: number): [P3, P3, P3] {
  const [ca, sa, cb, sb] = [Math.cos(a), Math.sin(a), Math.cos(b), Math.sin(b)];
  return [[-sa, ca, 0], [ca * sb, sa * sb, -cb], [ca * cb, sa * cb, sb]];
}
export const WAYS: [string, P3[]][] = [
  ["a square with one corner lifted", [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 1]]],
  ["a plus sign", ([[1, -1], [3, -1], [3, 1], [1, 1], [1, 3], [-1, 3], [-1, 1], [-3, 1], [-3, -1], [-1, -1], [-1, -3], [1, -3]] as P[]).map(([x, y]) => [x, y, 0])],
  ["a knot", [[3, 2, 2], [3, 3, 0], [-1, -2, -1], [1, 1, 3], [3, 2, -3], [-3, -3, -2]]],
];
