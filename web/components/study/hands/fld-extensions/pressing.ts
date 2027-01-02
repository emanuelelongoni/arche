// The numbers x + ys with s² = d, written as [x, y], and what multiplication by one of them does to the plane.
import { gcd } from "../numbers.ts";

export type Two = [number, number];

export const times = (d: number, [x, y]: Two, [p, q]: Two): Two => [x * p + d * y * q, x * q + y * p];
/** (x + ys)(x − ys) = x² − dy². Its absolute value is the area of the image of a unit square. */
export const size = (d: number, [x, y]: Two) => x * x - d * y * y;
/** 1/a as a pair of whole numbers over one positive whole number, or null if a has no inverse. */
export function inverse(d: number, a: Two): { top: Two; under: number } | null {
  const n = size(d, a);
  if (!n) return null;
  const g = gcd(gcd(a[0], a[1]), n) * Math.sign(n);
  return { top: [a[0] / g + 0, -a[1] / g + 0], under: n / g };
}
/** 1 − 2s, as one writes it. */
export function said([x, y]: Two) {
  if (!y) return `${x < 0 ? "−" : ""}${Math.abs(x)}`;
  const s = `${Math.abs(y) === 1 ? "" : Math.abs(y)}s`;
  return x ? `${x < 0 ? "−" : ""}${Math.abs(x)} ${y < 0 ? "−" : "+"} ${s}` : `${y < 0 ? "−" : ""}${s}`;
}

/** The part of the line from p in the direction u that lies in the box |x| ≤ w, |y| ≤ h, as two points, or null. */
export function within([p, q]: Two, [u, v]: Two, w: number, h: number): [Two, Two] | null {
  let [lo, hi] = [-Infinity, Infinity];
  for (const [at, step, half] of [[p, u, w], [q, v, h]]) {
    if (!step) {
      if (Math.abs(at) > half) return null;
      continue;
    }
    const [s, t] = [(-half - at) / step, (half - at) / step];
    lo = Math.max(lo, Math.min(s, t));
    hi = Math.min(hi, Math.max(s, t));
  }
  return lo < hi ? [[p + lo * u, q + lo * v], [p + hi * u, q + hi * v]] : null;
}
/** The image of the net of whole numbers under multiplication by a, which has an inverse, in this box. */
export function net(d: number, a: Two, w: number, h: number) {
  const as = times(d, a, [0, 1]);
  const n = Math.abs(size(d, a));
  return ([[a, as], [as, a]] as [Two, Two][]).flatMap(([step, along]) => {
    // Seen along `along`, the lines are n / |along| apart, and the corners of the box are the farthest points.
    const most = Math.floor((w * Math.abs(along[1]) + h * Math.abs(along[0])) / n);
    return Array.from({ length: 2 * most + 1 }, (_, i) => within([(i - most) * step[0], (i - most) * step[1]], along, w, h)).filter((l) => l !== null);
  });
}
