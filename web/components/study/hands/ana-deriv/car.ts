// A car between two cameras: its way in kilometres at whole minutes, from 0 to 10 in four minutes.

export const AVERAGE = 2.5; // kilometres in a minute
export type Way = number[];
const pace = (w: Way) => w.slice(1).map((v, i) => v - w[i]);
/** The speed at each whole minute, chosen so that the way never goes back (harmonic means of the neighbours). */
export function speeds(w: Way): number[] {
  const p = pace(w);
  return w.map((_, i) => (i === 0 ? p[0] : i === p.length ? p[i - 1] : p[i - 1] && p[i] ? 2 / (1 / p[i - 1] + 1 / p[i]) : 0));
}
/** The speed s of a minute after the minute i, for the smooth car a quadratic function. */
const quad = (w: Way, i: number) => {
  const [p, m] = [pace(w), speeds(w)];
  const A = 3 * (m[i] + m[i + 1] - 2 * p[i]);
  const B = 2 * (3 * p[i] - 2 * m[i] - m[i + 1]);
  return [A, B, m[i]];
};
const cell = (w: Way, t: number) => Math.min(w.length - 2, Math.floor(t));
export const speed = (w: Way, t: number) => {
  const i = cell(w, t);
  const [A, B, C] = quad(w, i);
  return (A * (t - i) + B) * (t - i) + C;
};
export const way = (w: Way, t: number) => {
  const i = cell(w, t);
  const [A, B, C] = quad(w, i);
  const s = t - i;
  return w[i] + ((A * s) / 3 + B / 2) * s * s + C * s;
};
/** When the smooth car drives at the average speed. "always" if it never drives otherwise. */
export function moments(w: Way): number[] | "always" {
  if (pace(w).every((p) => p === AVERAGE)) return "always";
  const out: number[] = [];
  for (let i = 0; i < w.length - 1; i++) {
    const [A, B, C0] = quad(w, i);
    const C = C0 - AVERAGE;
    const roots = Math.abs(A) < 1e-12 ? (Math.abs(B) < 1e-12 ? [] : [-C / B]) : B * B - 4 * A * C < -1e-12 ? [] : [-1, 1].map((e) => (-B + e * Math.sqrt(Math.max(0, B * B - 4 * A * C))) / (2 * A));
    for (const s of roots) if (s > -1e-9 && s < 1 + 1e-9 && i + s > 1e-9 && i + s < w.length - 1 - 1e-9) out.push(i + s);
  }
  return out.sort((a, b) => a - b).filter((t, i, all) => !i || t - all[i - 1] > 1e-6);
}
/** The minutes that the car with a jumping needle drives at the average speed. */
export const jumping = (w: Way) => pace(w).flatMap((p, i) => (p === AVERAGE ? [i] : []));
export const steps = pace;
