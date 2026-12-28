// u_t + u u_x = 0 for a start that is straight between knots at the places 0, 1, 2, … and constant beyond them.
export type Start = number[];
export function start(f: Start, y: number): number {
  if (y <= 0) return f[0];
  if (y >= f.length - 1) return f[f.length - 1];
  const i = Math.floor(y);
  return f[i] + (y - i) * (f[i + 1] - f[i]);
}
/** The steepest slope downwards (or the flattest, if none falls). */
export const steepest = (f: Start) => Math.min(...f.slice(1).map((v, i) => v - f[i]));
/** When the first jump is born, or null. */
export const breaks = (f: Start) => (steepest(f) < 0 ? -1 / steepest(f) : null);
/** The amount of u from 0 to y. */
export function amount(f: Start, y: number): number {
  if (y <= 0) return f[0] * y;
  let sum = 0;
  for (let i = 0; i < f.length - 1; i++) {
    if (y <= i + 1) return sum + ((y - i) * (f[i] + start(f, y))) / 2;
    sum += (f[i] + f[i + 1]) / 2;
  }
  return sum + (y - f.length + 1) * f[f.length - 1];
}
/**
 * The place y from which the value at x comes at the time t > 0 (Lax, Oleinik): the one where
 * amount(y) + (x - y)²/2t is smallest. On each piece this is a parabola or a line, so its lowest point is known.
 */
export function origin(f: Start, x: number, t: number): number {
  const n = f.length - 1;
  const cost = (y: number) => amount(f, y) + (x - y) ** 2 / (2 * t);
  const tries = f.map((_, i) => i);
  if (x - t * f[0] < 0) tries.push(x - t * f[0]);
  if (x - t * f[n] > n) tries.push(x - t * f[n]);
  for (let i = 0; i < n; i++) {
    const m = f[i + 1] - f[i];
    // y + t (f_i + m (y - i)) = x
    if (1 + t * m > 1e-12) {
      const y = (x - t * (f[i] - m * i)) / (1 + t * m);
      if (y > i && y < i + 1) tries.push(y);
    }
  }
  return tries.reduce((a, b) => (cost(b) < cost(a) - 1e-12 ? b : a));
}
export const value = (f: Start, x: number, t: number) => (t <= 0 ? start(f, x) : start(f, origin(f, x, t)));
export interface Jump {
  at: number;
  from: number;
  to: number;
}
/** The jumps between two places at the time t: where the origin leaps. */
export function jumps(f: Start, t: number, a: number, b: number): Jump[] {
  if (t <= 0) return [];
  const out: Jump[] = [];
  const N = 600;
  let [x, y] = [a, origin(f, a, t)];
  for (let i = 1; i <= N; i++) {
    const [x2, y2] = [a + ((b - a) * i) / N, origin(f, a + ((b - a) * i) / N, t)];
    let [l, r, yl, yr] = [x, x2, y, y2];
    for (let k = 0; k < 40; k++) {
      const mid = (l + r) / 2;
      const ym = origin(f, mid, t);
      if (ym - yl > yr - ym) [r, yr] = [mid, ym];
      else [l, yl] = [mid, ym];
    }
    const [from, to] = [start(f, yl), start(f, yr)];
    if (yr - yl > 1e-3 && from - to > 0.02) out.push({ at: l, from, to });
    [x, y] = [x2, y2];
  }
  return out.filter((j, i) => i === 0 || j.at - out[i - 1].at > 1e-6);
}
