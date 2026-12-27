/** Metres, seconds, kilograms: how often each is multiplied when the units of length, time and mass get smaller. */
export type Dimension = [number, number, number];
export const SWING: { sign: string; of: Dimension; value: number }[] = [
  { sign: "T", of: [0, 1, 0], value: 2 * Math.PI * Math.sqrt(1 / 9.8) },
  { sign: "l", of: [1, 0, 0], value: 1 },
  { sign: "g", of: [1, -2, 0], value: 9.8 },
  { sign: "m", of: [0, 0, 1], value: 0.2 },
  { sign: "d", of: [1, 0, 0], value: 0.05 },
];
export const dimension = (c: number[]): Dimension => [0, 1, 2].map((k) => SWING.reduce((s, q, i) => s + c[i] * q.of[k], 0)) as Dimension;
/** The number of a quantity after the change to units of so many metres, seconds and kilograms. */
export const inUnits = (v: number, of: Dimension, unit: Dimension) => v / unit.reduce((s, u, k) => s * u ** of[k], 1);
export const product = (c: number[], unit: Dimension) => SWING.reduce((s, q, i) => s * inUnits(q.value, q.of, unit) ** c[i], 1);
/** A foot, a minute, a gram. */
export const OTHER: Dimension = [0.3048, 60, 0.001];

/** The time of a small swing in seconds, from the law of motion. */
export const swing = (l: number, g: number) => 2 * Math.PI * Math.sqrt(l / g);

const UP: Record<string, string> = { "-": "⁻", "0": "⁰", "1": "¹", "2": "²", "3": "³", "4": "⁴", "5": "⁵", "6": "⁶", "7": "⁷", "8": "⁸", "9": "⁹" };
export const up = (n: number) => (n === 1 ? "" : [...String(n)].map((c) => UP[c]).join(""));
/** A number with so many digits that it says something, whatever its size. */
export function digits(v: number) {
  if (v === 0) return "0";
  const e = Math.floor(Math.log10(Math.abs(v)) + 1e-9);
  if (e > 5 || e < -4) return `${(v / 10 ** e).toFixed(1)} · 10${up(e) || ""}`;
  return Number(v.toPrecision(3)).toFixed(Math.max(0, Math.min(6, 2 - e))).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
}
