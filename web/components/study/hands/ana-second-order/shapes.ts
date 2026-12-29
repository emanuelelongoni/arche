/** The land between the two parabolas, and what a straight line through its middle sees. */
export const land = (x: number, y: number) => (y - x * x) * (y - 2 * x * x);
/** How far along the line with this angle, in degrees, the ground stays above zero. Infinite along the two axes. */
export function width(angle: number) {
  const [c, s] = [Math.cos((angle * Math.PI) / 180), Math.sin((angle * Math.PI) / 180)];
  return Math.abs(s) < 1e-9 || Math.abs(c) < 1e-9 ? Infinity : Math.abs(s) / (2 * c * c);
}
export const along = (angle: number, t: number) => land(t * Math.cos((angle * Math.PI) / 180), t * Math.sin((angle * Math.PI) / 180));

/** The form ax² + 2bxy + cy², its value in a direction, and its least and largest value on the unit circle. */
export type Form = [number, number, number];
export const value = ([a, b, c]: Form, w: number) => a * Math.cos(w) ** 2 + 2 * b * Math.cos(w) * Math.sin(w) + c * Math.sin(w) ** 2;
export function range([a, b, c]: Form): [number, number] {
  const [m, r] = [(a + c) / 2, Math.hypot((a - c) / 2, b)];
  return [m - r, m + r];
}
export function kind(f: Form): "pit" | "peak" | "pass" | "silent" {
  const n = f[0] * f[2] - f[1] * f[1];
  return n < 0 ? "pass" : n === 0 ? "silent" : f[0] > 0 ? "pit" : "peak";
}
/** The pieces of the line on which the form has the value v, inside a circle of radius R, as lists of points. */
export function contour(f: Form, v: number, R: number, n = 720): [number, number][][] {
  const out: [number, number][][] = [];
  let now: [number, number][] = [];
  for (let i = 0; i <= n; i++) {
    const w = (2 * Math.PI * i) / n;
    const q = value(f, w) / v;
    const r = q > 0 ? 1 / Math.sqrt(q) : Infinity;
    if (r <= R) now.push([r * Math.cos(w), r * Math.sin(w)]);
    else if (now.length) {
      out.push(now);
      now = [];
    }
  }
  if (now.length) out.push(now);
  return out.filter((p) => p.length > 1);
}
