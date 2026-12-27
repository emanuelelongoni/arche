// Closed ways with corners in the plane, polynomials by their zeros, and what integrals along them give.

export type Point = [number, number];
const TAU = 2 * Math.PI;
export const mul = ([a, b]: Point, [c, d]: Point): Point => [a * c - b * d, a * d + b * c];
export const sub = ([a, b]: Point, [c, d]: Point): Point => [a - c, b - d];
export const size = ([a, b]: Point) => Math.hypot(a, b);
export const cross = ([a, b]: Point, [c, d]: Point) => a * d - b * c;
export const inverse = ([a, b]: Point): Point => [a / (a * a + b * b), -b / (a * a + b * b)];
export const power = (z: Point, n: number): Point => (n ? mul(z, power(z, n - 1)) : [1, 0]);
export const polar = (r: number, turns: number): Point => [r * Math.cos(TAU * turns), r * Math.sin(TAU * turns)];

const sides = (w: Point[]) => w.map((p, i): [Point, Point] => [p, w[(i + 1) % w.length]]);
/** The distance of a point from the way. */
export const distance = (w: Point[], a: Point) =>
  Math.min(
    ...sides(w).map(([p, q]) => {
      const [d, e] = [sub(q, p), sub(a, p)];
      const l = d[0] ** 2 + d[1] ** 2;
      const t = l ? Math.min(1, Math.max(0, (e[0] * d[0] + e[1] * d[1]) / l)) : 0;
      return Math.hypot(e[0] - t * d[0], e[1] - t * d[1]);
    }),
  );
/** The area with signs: once for each time that the way goes round it counterclockwise. */
export const area = (w: Point[]) => sides(w).reduce((s, [p, q]) => s + cross(p, q), 0) / 2;
/** How often the way goes round a point, or null if it runs through it: the angles of its sides, seen from there. */
export function turns(w: Point[], a: Point): number | null {
  if (distance(w, a) < 1e-9) return null;
  return Math.round(sides(w).reduce((s, [p, q]) => {
    const [u, v] = [sub(p, a), sub(q, a)];
    return s + Math.atan2(cross(u, v), u[0] * v[0] + u[1] * v[1]);
  }, 0) / TAU) + 0; // never -0
}
/** Where the way crosses a ray from a point, and whether it does so to the left (1) or to the right (-1). */
export function crossings(w: Point[], a: Point, degrees: number): { at: Point; sign: 1 | -1 }[] {
  const d = polar(1, degrees / 360);
  return sides(w).flatMap(([p, q]) => {
    const [s, t] = [cross(d, sub(p, a)), cross(d, sub(q, a))];
    if (s >= 0 === t >= 0) return [];
    const k = s / (s - t);
    const at: Point = [p[0] + k * (q[0] - p[0]), p[1] + k * (q[1] - p[1])];
    const e = sub(at, a);
    return e[0] * d[0] + e[1] * d[1] > 0 ? [{ at, sign: t >= 0 ? (1 as const) : (-1 as const) }] : [];
  });
}
/** A point far from the way in each bounded region that is not too narrow, with the number of turns round it. */
export function regions(w: Point[], X = 4, Y = 3, step = 0.1): { at: Point; n: number }[] {
  const [cols, rows] = [Math.round((2 * X) / step) + 1, Math.round((2 * Y) / step) + 1];
  const at = (k: number): Point => [-X + (k % cols) * step, -Y + Math.floor(k / cols) * step];
  const far = Array.from({ length: cols * rows }, (_, k) => distance(w, at(k)));
  const seen = far.map((d) => d < step * 0.75);
  const found: { at: Point; n: number }[] = [];
  for (let k = 0; k < far.length; k++) {
    if (seen[k]) continue;
    const queue = [k];
    seen[k] = true;
    let [best, edge] = [k, false];
    for (let i = 0; i < queue.length; i++) {
      const c = queue[i];
      const [x, y] = [c % cols, Math.floor(c / cols)];
      if (far[c] > far[best]) best = c;
      if (!x || !y || x === cols - 1 || y === rows - 1) edge = true;
      for (const [u, v] of [[x - 1, y], [x + 1, y], [x, y - 1], [x, y + 1]])
        if (u >= 0 && v >= 0 && u < cols && v < rows && !seen[v * cols + u]) {
          seen[v * cols + u] = true;
          queue.push(v * cols + u);
        }
    }
    if (!edge && far[best] > 0.22) found.push({ at: at(best), n: turns(w, at(best))! });
  }
  return found;
}

/** The value of (z - a)(z - b)… + c. */
export const product = (zeros: Point[], z: Point, c: Point = [0, 0]): Point => {
  const p = zeros.reduce((s, a) => mul(s, sub(z, a)), [1, 0] as Point);
  return [p[0] + c[0], p[1] + c[1]];
};
/** The zeros of (z - a)(z - b)… + c, by the method of Durand and Kerner. */
export function moved(zeros: Point[], c: Point): Point[] {
  let r = zeros.map((_, i) => polar(1.3 + 0.1 * i, (i + 0.21) / zeros.length));
  for (let k = 0; k < 400; k++)
    r = r.map((z, i) => {
      const below = r.reduce((s, o, j) => (j === i ? s : mul(s, sub(z, o))), [1, 0] as Point);
      return size(below) < 1e-14 ? z : sub(z, mul(product(zeros, z, c), inverse(below)));
    });
  return r;
}
/** About the least size of the product on the circle round 0 with the radius R: the lowest place found from many beginnings, the directions of the zeros among them. */
export const least = (zeros: Point[], R: number, c: Point = [0, 0]) => {
  const f = (t: number) => size(product(zeros, polar(R, t), c));
  const all = Array.from({ length: 720 }, (_, i) => f(i / 720));
  const low = all.flatMap((v, i) => (v <= all[(i + 1) % 720] && v <= all[(i + 719) % 720] ? [i / 720] : []));
  return Math.min(...[...low, ...zeros.map(([x, y]) => Math.atan2(y, x) / TAU)].map((t) => {
    for (let d = 1 / 720; d > 1e-10; d /= 2) for (const u of [t - d, t + d]) if (f(u) < f(t)) t = u;
    return f(t);
  }));
};
/**
 * Whether the product is larger than `length` on the whole circle: true and false are proved, up to a margin for rounding, and null means undecided.
 * On an arc whose points are at most h from its middle w, the product is at least that of the numbers max(0, |w - a| - h).
 */
export function above(zeros: Point[], R: number, length: number, budget = 20000): boolean | null {
  const margin = 1e-9 * (1 + length);
  if (least(zeros, R) < length - margin) return false;
  const arcs = Array.from({ length: 64 }, (_, i): [number, number] => [(i + 0.5) / 64, 1 / 128]);
  for (let i = 0; i < arcs.length; i++) {
    if (i > budget) return null;
    const [t, half] = arcs[i];
    const w = polar(R, t);
    const far = zeros.map((a) => size(sub(w, a)));
    if (far.reduce((s, d) => s * d, 1) < length - margin) return false;
    const h = TAU * R * half;
    if (far.reduce((s, d) => s * Math.max(0, d - h), 1) <= length + margin) arcs.push([t - half / 2, half / 2], [t + half / 2, half / 2]);
  }
  return true;
}
/**
 * The values on the circle, so close together that no turn round 0 is missed between two of them.
 * The direction of the product changes by at most the sum of the angles under which its zeros see the arc, so an arc is halved until that sum is small.
 * Only arcs that come nearer to a zero than its rounding (1e-3 for four zeros in one place) are halved to the end: there the values are nearly 0.
 */
export function around(zeros: Point[], R: number, c: Point = [0, 0], step = 0.3): Point[] {
  const f = (t: number) => product(zeros, polar(R, t), c);
  const own = size(c) ? moved(zeros, c) : zeros;
  const wide = (t: number, half: number) => {
    const w = polar(R, t);
    return own.reduce((s, a) => s + 2 * Math.asin(Math.min(1, (TAU * R * half) / Math.max(1e-12, size(sub(w, a)) - 1e-3))), 0);
  };
  const between = (t: number, half: number, depth: number): Point[] =>
    !depth || wide(t, half) < step ? [f(t - half)] : [...between(t - half / 2, half / 2, depth - 1), ...between(t + half / 2, half / 2, depth - 1)];
  return Array.from({ length: 360 }, (_, i) => between((i + 0.5) / 360, 1 / 720, 14)).flat();
}
/** Where the product of the distances to pins on the unit circle is largest on this circle: the place in turns, and the product. */
export function highest(pins: number[]): [number, number] {
  const all = pins.map((t) => polar(1, t));
  const f = (t: number) => size(product(all, polar(1, t)));
  let best = 0;
  for (let i = 1; i < 720; i++) if (f(i / 720) > f(best)) best = i / 720;
  for (let d = 1 / 720; d > 1e-9; d /= 2) for (const t of [best - d, best + d]) if (f(t) > f(best)) best = t;
  return [best, f(best)];
}

const conj = ([a, b]: Point): Point => [a, -b];
/** What n corners say about z^k: the average of the powers of the corners with the weights 1 + z/w + … + (z/w)^(n-1). */
export function said(n: number, k: number, z: Point): Point {
  let s: Point = [0, 0];
  for (let j = 0; j < n; j++) {
    const w = polar(1, j / n);
    const v = mul(power(w, k), weight(n, w, z));
    s = [s[0] + v[0] / n, s[1] + v[1] / n];
  }
  return s;
}
export function weight(n: number, w: Point, z: Point): Point {
  let s: Point = [0, 0];
  for (let j = 0; j < n; j++) {
    const v = power(mul(z, conj(w)), j);
    s = [s[0] + v[0], s[1] + v[1]];
  }
  return s;
}

export const exp = ([a, b]: Point): Point => [Math.exp(a) * Math.cos(b), Math.exp(a) * Math.sin(b)];
const cos = ([a, b]: Point): Point => [Math.cos(a) * Math.cosh(b), -Math.sin(a) * Math.sinh(b)];
const sin = ([a, b]: Point): Point => [Math.sin(a) * Math.cosh(b), Math.cos(a) * Math.sinh(b)];
/** Three functions with a hole at 0, one of each kind. */
export const HOLES: ((z: Point) => Point)[] = [(z) => mul(sin(z), inverse(z)), (z) => mul(cos(z), inverse(power(z, 3))), (z) => exp(inverse(z))];

/** Three functions to integrate along the line and back on a half circle above it. */
export const LINES: ((z: Point) => Point)[] = [
  (z) => inverse(sub(power(z, 4), [-1, 0])),
  (z) => mul(cos(z), inverse(sub(power(z, 2), [-1, 0]))),
  (z) => mul(exp([-z[1], z[0]]), inverse(sub(power(z, 2), [-1, 0]))),
];
/** 2πi times the sum of the residues above the line. All three are real. */
export const ROUND = [Math.PI / Math.SQRT2, Math.PI * Math.cosh(1), Math.PI / Math.E];
const simpson = (f: (t: number) => number, a: number, b: number, n = 1200) => {
  let s = f(a) + f(b);
  for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + ((b - a) * i) / n);
  return (s * (b - a)) / n / 3;
};
/** The real parts of the integral from -R to R, and of the one back on the half circle. The imaginary parts are 0, for all three functions are conjugated by z ↦ -z̄. */
export const line = (f: (z: Point) => Point, R: number) => simpson((x) => f([x, 0])[0], -R, R);
export const back = (f: (z: Point) => Point, R: number) => simpson((t) => {
  const z = polar(R, t);
  return mul(f(z), [-TAU * z[1], TAU * z[0]])[0];
}, 0, 0.5);
