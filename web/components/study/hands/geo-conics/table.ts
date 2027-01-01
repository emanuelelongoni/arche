export type P = readonly [number, number];
/** The table: half axes 4 and 3, foci (±√7, 0). */
export const [A, B] = [4, 3];
export const C = Math.sqrt(7);
export const dist = (p: P, q: P) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const oval = (a: number, b: number, mid: P = [0, 0]): P[] => Array.from({ length: 120 }, (_, i) => [mid[0] + a * Math.cos((i * Math.PI) / 60), mid[1] + b * Math.sin((i * Math.PI) / 60)]);

/** The line ux + vy = w through two points. */
export type Line = readonly [number, number, number];
export const line = (p: P, q: P): Line => {
  const [u, v] = [q[1] - p[1], p[0] - q[0]];
  return [u, v, u * p[0] + v * p[1]];
};
export const meet = (l: Line, m: Line): P | null => {
  const d = l[0] * m[1] - l[1] * m[0];
  return Math.abs(d) < 1e-9 ? null : [(l[2] * m[1] - l[1] * m[2]) / d, (l[0] * m[2] - l[2] * m[0]) / d];
};

/** The cut of the cone x² + y² = z² by a plane at the distance 9/4 from its tip, whose normal has the angle `tilt` (in degrees) with the axis. */
export const FAR = 9 / 4;
export function section(tilt: number) {
  const t = (tilt * Math.PI) / 180;
  const cos = Math.cos(2 * t);
  const flat = Math.abs(cos) < 1e-9;
  const kind = flat ? "parabola" : cos > 0 ? (tilt === 0 ? "circle" : "ellipse") : "hyperbola";
  const [k, s] = [Math.cos(t), Math.SQRT1_2];
  /** The heights of the centres of the balls on the axis. */
  const balls = flat ? [FAR / (2 * s)] : [FAR / (k + s), FAR / (k - s)];
  return { kind, balls, a: flat ? Infinity : FAR / Math.abs(cos), b: flat ? Infinity : FAR / Math.sqrt(Math.abs(cos)), bend: Math.SQRT2 * Math.sin(t) } as const;
}

/** The ball that runs from p to q is reflected at q and comes to the next point of the edge. */
export function bounce(p: P, q: P, a = A, b = B): P {
  const d = [q[0] - p[0], q[1] - p[1]];
  const n = [q[0] / a ** 2, q[1] / b ** 2];
  const l = (2 * (d[0] * n[0] + d[1] * n[1])) / (n[0] ** 2 + n[1] ** 2);
  const e = [d[0] - l * n[0], d[1] - l * n[1]];
  const t = (-2 * ((q[0] * e[0]) / a ** 2 + (q[1] * e[1]) / b ** 2)) / (e[0] ** 2 / a ** 2 + e[1] ** 2 / b ** 2);
  return [q[0] + t * e[0], q[1] + t * e[1]];
}
/** Where a ball that lies at p on the edge and is kicked towards c first meets the edge. */
export function hit(p: P, c: P, a = A, b = B): P {
  const d = [c[0] - p[0], c[1] - p[1]];
  const t = (-2 * ((p[0] * d[0]) / a ** 2 + (p[1] * d[1]) / b ** 2)) / (d[0] ** 2 / a ** 2 + d[1] ** 2 / b ** 2);
  return [p[0] + t * d[0], p[1] + t * d[1]];
}
export function path(p: P, c: P, n: number): P[] {
  const out: P[] = [p, hit(p, c)];
  while (out.length <= n) out.push(bounce(out[out.length - 2], out[out.length - 1]));
  return out;
}
/** The number that the ball keeps: w² − c²u² for the line with a unit normal. */
export function kept(p: P, q: P, c = C) {
  const [u, v, w] = line(p, q);
  return (w * w - c * c * u * u) / (u * u + v * v);
}

/** The closed path with four bounces from the point of the edge at the angle t, and the corners of its rectangle of tangents. */
export function box(t: number) {
  const p: P = [A * Math.cos(t), B * Math.sin(t)];
  const s = Math.hypot(A, B);
  const n = [p[0] / A ** 2, p[1] / B ** 2];
  const m = Math.hypot(n[0], n[1]);
  const [u, v, h] = [n[0] / m, n[1] / m, 1 / m];
  const r = Math.sqrt(s * s - h * h);
  const corner: P = [h * u - r * v, h * v + r * u];
  const w = -v * corner[0] + u * corner[1];
  const q: P = [(-(A ** 2) * v) / w, (B ** 2 * u) / w];
  const back = (x: P): P => [-x[0], -x[1]];
  const other: P = [h * u + r * v, h * v - r * u];
  return { path: [p, q, back(p), back(q)] as P[], corners: [corner, back(other), back(corner), other] as P[] };
}

/** The conic x²/16 + y²/9 + λxy = 1 through the four nails and a fifth point; null for a point on an axis. */
export const mixed = ([x, y]: P) => (x * y === 0 ? null : (1 - x ** 2 / 16 - y ** 2 / 9) / (x * y));
/** The curve in pieces, as far as it lies in the rectangle with the half sides X and Y. */
export function pieces(lam: number, X: number, Y: number): P[][] {
  const out: P[][] = [[]];
  /** The point in the direction of the angle h, or null if it is outside the rectangle. */
  const seen = (h: number): P | null => {
    const [c, s] = [Math.cos(h), Math.sin(h)];
    const v = (c * c) / 16 + lam * c * s + (s * s) / 9;
    const r = v > 1e-9 ? 1 / Math.sqrt(v) : Infinity;
    return r * Math.abs(c) < X && r * Math.abs(s) < Y ? [r * c, r * s] : null;
  };
  /** The last point that is seen on the way from the angle `on` to the angle `off`. */
  const rim = (on: number, off: number) => {
    for (let j = 0; j < 40; j++) {
      const mid = (on + off) / 2;
      if (seen(mid)) on = mid;
      else off = mid;
    }
    return seen(on)!;
  };
  const step = Math.PI / 360;
  for (let i = 0; i <= 720; i++) {
    const p = seen(i * step);
    const before = i > 0 && seen((i - 1) * step);
    if (p && i > 0 && !before) out[out.length - 1].push(rim(i * step, (i - 1) * step));
    if (p) out[out.length - 1].push(p);
    else if (before) {
      out[out.length - 1].push(rim((i - 1) * step, i * step));
      out.push([]);
    }
  }
  return out.filter((p) => p.length > 1);
}

export const at = (t: number, a = A, b = B): P => [a * Math.cos(t), b * Math.sin(t)];
/** Pascal's construction: five points and a line g through the first one give X, Y, Z and the sixth point on g. */
export function sixth(p: readonly P[], g: Line) {
  const X = meet(line(p[0], p[1]), line(p[3], p[4]));
  const Z = meet(line(p[2], p[3]), g);
  const Y = X && Z && meet(line(X, Z), line(p[1], p[2]));
  const six = Y && meet(line(p[4], Y), g);
  return X && Y && Z && six ? { X, Y, Z, six } : null;
}

/** The next point of the chain around the ellipse with the half axes a and b, on the circle of radius R, as an angle. */
export function step(t: number, R: number, a = A, b = B) {
  const h = (s: number) => Math.hypot(a * Math.cos(s), b * Math.sin(s));
  let [lo, hi] = [t, t + Math.PI / 2];
  for (let i = 0; i < 50; i++) {
    const m = (lo + hi) / 2;
    if (m - Math.acos(h(m) / R) < t) lo = m;
    else hi = m;
  }
  return lo + Math.acos(h(lo) / R);
}
export function chain(t: number, R: number, n: number) {
  const out = [t];
  for (let i = 0; i < n; i++) out.push(step(out[i], R));
  return out;
}
/** Angles that cut the circle of radius R into n parts of equal length in the measure that the steps keep, beginning at t. */
export function marks(t: number, R: number, n: number) {
  const N = 3600;
  const g = (s: number) => 1 / Math.sqrt(R * R * (Math.cos(s) ** 2 / A ** 2 + Math.sin(s) ** 2 / B ** 2) - 1);
  const sum = [0];
  for (let i = 0; i < N; i++) sum.push(sum[i] + g(t + ((i + 0.5) * 2 * Math.PI) / N));
  const out: number[] = [];
  for (let j = 0, i = 0; j < n; j++) {
    const want = (sum[N] * j) / n;
    while (sum[i + 1] < want) i++;
    out.push(t + ((i + (want - sum[i]) / (sum[i + 1] - sum[i])) * 2 * Math.PI) / N);
  }
  return out;
}
/** The length of one step in this measure, as a part of the whole circle. */
export function part(R: number) {
  const N = 3600;
  const g = (s: number) => 1 / Math.sqrt(R * R * (Math.cos(s) ** 2 / A ** 2 + Math.sin(s) ** 2 / B ** 2) - 1);
  const add = (from: number, to: number) => {
    let s = 0;
    for (let i = 0; i < N; i++) s += g(from + ((i + 0.5) * (to - from)) / N);
    return (s * (to - from)) / N;
  };
  return add(0, step(0, R)) / add(0, 2 * Math.PI);
}
