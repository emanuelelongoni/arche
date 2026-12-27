// The two parabolas seen along a line, and forms As² + 2Bst + Ct².
import type { Vec } from "../contours";

export const parabolas = (x: number, y: number) => (y - x * x) * (y - 2 * x * x);
/** How far one goes up from (0, 0) in the direction of the angle, for all of the way (Infinity) or until this distance. */
export function stretch(deg: number) {
  const [c, s] = [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
  return s < 1e-12 || Math.abs(c) < 1e-12 ? Infinity : s / (2 * c * c);
}

export type Form = { A: number; B: number; C: number };
export const value = ({ A, B, C }: Form, [s, t]: Vec) => A * s * s + 2 * B * s * t + C * t * t;
export type Verdict = "pit" | "peak" | "pass" | "silent";
export function verdict({ A, B, C }: Form): Verdict {
  const d = A * C - B * B;
  return d < 0 ? "pass" : d === 0 ? "silent" : A > 0 ? "pit" : "peak";
}
/** The least and the greatest value on the unit circle, each with a direction in which it is taken. */
export function extremes({ A, B, C }: Form): { value: number; at: Vec }[] {
  const [m, w] = [(A + C) / 2, Math.hypot((A - C) / 2, B)];
  const a = Math.atan2(B, (A - C) / 2) / 2;
  const top: Vec = [Math.cos(a), Math.sin(a)];
  return [
    { value: m - w, at: [-top[1], top[0]] },
    { value: m + w, at: top },
  ];
}
