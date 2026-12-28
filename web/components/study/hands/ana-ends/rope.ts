// A rope on [0, 1] that is held at both ends, with a pull p > 0 along it and the mass 1: -(p u')' = λ u.
// The pull goes smoothly through the values at equally spaced knots.

export type Pull = number[];
export const STEPS = 400;

/** A smooth curve through the knots that stays between neighbouring values (Fritsch and Carlson). */
export function pull(knots: Pull): (x: number) => number {
  const n = knots.length - 1;
  const rise = Array.from({ length: n }, (_, i) => (knots[i + 1] - knots[i]) * n);
  const slope = knots.map((_, i) => {
    if (i === 0) return rise[0];
    if (i === n) return rise[n - 1];
    const [l, r] = [rise[i - 1], rise[i]];
    return l * r <= 0 ? 0 : (2 * l * r) / (l + r);
  });
  return (x) => {
    const i = Math.min(n - 1, Math.max(0, Math.floor(x * n)));
    const t = x * n - i;
    const [a, b, c, d] = [knots[i], knots[i + 1], slope[i] / n, slope[i + 1] / n];
    return a * (1 + 2 * t) * (1 - t) ** 2 + c * t * (1 - t) ** 2 + b * t * t * (3 - 2 * t) + d * t * t * (t - 1);
  };
}

/** The integral of f from 0 to each of the places i / STEPS, by Simpson's rule. */
export function sums(f: (x: number) => number): number[] {
  const out = [0];
  const h = 1 / STEPS;
  for (let i = 0; i < STEPS; i++) out.push(out[i] + (h / 6) * (f(i * h) + 4 * f((i + 0.5) * h) + f((i + 1) * h)));
  return out;
}

const between = (values: number[], x: number) => {
  const i = Math.min(STEPS - 1, Math.floor(x * STEPS));
  const t = x * STEPS - i;
  return values[i] * (1 - t) + values[i + 1] * t;
};

export interface Rope {
  p: (x: number) => number;
  /** How far x gives way to a push of size 1 at s. */
  green: (x: number, s: number) => number;
  /** The integral of green(x, x). */
  area: number;
  /** The time that a short wave needs from end to end. */
  time: number;
}
export function rope(knots: Pull): Rope {
  const p = pull(knots);
  const r = sums((x) => 1 / p(x));
  const all = r[STEPS];
  const green = (x: number, s: number) => (between(r, Math.min(x, s)) * (all - between(r, Math.max(x, s)))) / all;
  const diagonal = r.map((v) => (v * (all - v)) / all);
  const area = diagonal.reduce((a, v, i) => a + v * (i % STEPS === 0 ? 1 : i % 2 ? 4 : 2), 0) / (3 * STEPS);
  return { p, green, area, time: sums((x) => 1 / Math.sqrt(p(x)))[STEPS] };
}

/** The shot itself, with the slope 1 / p(0) at the start: the points (p u', u). */
export function shot(p: (x: number) => number, lambda: number): [number, number][] {
  const h = 1 / STEPS;
  const out: [number, number][] = [[1, 0]];
  const f = (x: number, [m, u]: [number, number]): [number, number] => [-lambda * u, m / p(x)];
  const go = (y: [number, number], k: [number, number], d: number): [number, number] => [y[0] + d * k[0], y[1] + d * k[1]];
  for (let i = 0; i < STEPS; i++) {
    const [x, y] = [i * h, out[i]];
    const k1 = f(x, y);
    const k2 = f(x + h / 2, go(y, k1, h / 2));
    const k3 = f(x + h / 2, go(y, k2, h / 2));
    const k4 = f(x + h, go(y, k3, h));
    out.push([y[0] + (h / 6) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]), y[1] + (h / 6) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])]);
  }
  return out;
}
/** The angle of the point (p u', u) along the rope, for a shot that begins with the angle 0. */
export function angles(p: (x: number) => number, lambda: number): number[] {
  const out = [0];
  shot(p, lambda).forEach(([m, u], i) => {
    if (!i) return;
    const a = Math.atan2(u, m);
    out.push(a + 2 * Math.PI * Math.round((out[i - 1] - a) / (2 * Math.PI)));
  });
  return out;
}
/** The first tones: the λ for which the angle at the far end is π, 2π, … */
export function tones(p: (x: number) => number, count: number): number[] {
  const top = Math.max(...Array.from({ length: 101 }, (_, i) => p(i / 100)));
  return Array.from({ length: count }, (_, i) => {
    // An even string with the largest pull has higher tones.
    let [low, high] = [0, top * ((i + 1) * Math.PI) ** 2 + 1];
    for (let k = 0; k < 40; k++) {
      const mid = (low + high) / 2;
      if (angles(p, mid)[STEPS] < (i + 1) * Math.PI) low = mid;
      else high = mid;
    }
    return (low + high) / 2;
  });
}
/** The rope at rest with the pull ε + x whose lower end is moved by 1: how far the place x follows. */
export const follows = (eps: number, x: number) => 1 - Math.log1p(x / eps) / Math.log1p(1 / eps);
