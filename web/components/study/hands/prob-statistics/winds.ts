/** Mean over the chi-like density of the length of X in d dimensions: X has unit normal errors around a point at the distance t from 0. */

const bell = (z: number) => Math.exp((-z * z) / 2) / Math.sqrt(2 * Math.PI);

/** e^(−y) I₀(y) for y ≥ 0, where I₀ is the Bessel function: the mean of e^(y(cos φ − 1)) over the circle. The width of the peak
 *  is about 1/√y, so the number of places grows with it. */
export function round0(y: number) {
  const n = 24 + Math.ceil(9 * Math.sqrt(y));
  let s = 0;
  for (let i = 0; i < n; i++) s += Math.exp(y * (Math.cos((2 * Math.PI * i) / n) - 1));
  return s / n;
}

/** The density of the length x > 0 of X. */
export function density(d: 1 | 2 | 3, t: number, x: number) {
  if (d === 1) return bell(x - t) + bell(x + t);
  if (d === 2) return x * Math.exp((-(x - t) * (x - t)) / 2) * round0(x * t);
  return t * x < 1e-6 ? 2 * x * x * bell(x) * Math.exp((-t * t) / 2) : ((x / t) * bell(x - t) * -Math.expm1(-2 * x * t));
}

/** What the rule X − aX/(b + ‖X‖²) saves at a truth at the distance t from 0: the mean of (2abd − a(a − 2(d−2))s)/(b + s)², s = ‖X‖². */
export function gain(d: 1 | 2 | 3, a: number, b: number, t: number, n = 240) {
  const [from, to] = [Math.max(0, t - 9), t + 9];
  const h = (to - from) / n;
  let sum = 0;
  for (let i = 0; i <= n; i++) {
    const x = from + i * h;
    const s = x * x;
    sum += (i === 0 || i === n ? 1 : i % 2 ? 4 : 2) * (((2 * b * d - (a - 2 * (d - 2)) * s) * a) / (b + s) ** 2) * density(d, t, x);
  }
  return (sum * h) / 3;
}

/** Whether the rule loses far away from 0. */
export const losesFar = (d: number, a: number) => a > 2 * (d - 2);

/** The distance from which on the rule loses: 0 if it loses everywhere, none if nowhere. There is at most one change of sign. */
export function turn(d: 1 | 2 | 3, a: number, b: number) {
  if (!losesFar(d, a)) return null;
  if (gain(d, a, b, 0) <= 0) return 0;
  let [lo, hi] = [0, 1];
  while (gain(d, a, b, hi) > 0) [lo, hi] = [hi, 2 * hi];
  for (let i = 0; i < 30; i++) {
    const m = (lo + hi) / 2;
    if (gain(d, a, b, m) > 0) lo = m;
    else hi = m;
  }
  return (lo + hi) / 2;
}
