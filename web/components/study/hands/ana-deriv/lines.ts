// A graph near one of its points, and a line through the point.

export interface Curve {
  name: string;
  /** f(x + h) - f(x) at the point that is looked at. */
  d: (h: number) => number;
  /** The slope there, if there is one. */
  slope: number | null;
}
const E = 1 / 64;
export const CURVES: Curve[] = [
  { name: "one graph", d: Math.abs, slope: null },
  { name: "another", d: (h) => (h * h) / (Math.hypot(h, E) + E), slope: 0 },
  { name: "x² at ½", d: (h) => h + h * h, slope: 1 },
  { name: "1/x at 1", d: (h) => -h / (1 + h), slope: -1 },
];
/** From this magnification on the page says what it sees. */
export const ENOUGH = 7;
/** By which part of the step h the line with the slope c misses the curve. */
export const part = ({ d }: Curve, c: number, h: number) => Math.abs(d(h) - c * h) / Math.abs(h);
