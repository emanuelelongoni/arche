// Polynomials of degree at most 2 in two letters, and their zeros on a square grid.

/** The coefficients of X², XY, Y², X, Y and 1. */
export type Conic = number[];
export const value = ([a, b, c, d, e, k]: Conic, x: number, y: number) => a * x * x + b * x * y + c * y * y + d * x + e * y + k;
/** The total degree, −1 for the polynomial 0. */
export const total = (f: Conic) => (f.slice(0, 3).some(Boolean) ? 2 : f.slice(3, 5).some(Boolean) ? 1 : f[5] ? 0 : -1);
export const zerosOn = (f: Conic, s: number) => Array.from({ length: s * s }, (_, i) => [i % s, Math.floor(i / s)]).filter(([x, y]) => !value(f, x, y));
export function text(f: Conic) {
  const letters = ["X²", "XY", "Y²", "X", "Y", ""];
  const parts = f.flatMap((c, i) => (c ? [`${c < 0 ? "− " : "+ "}${Math.abs(c) === 1 && i < 5 ? "" : Math.abs(c)}${letters[i]}`] : []));
  return parts.length ? parts.join(" ").replace(/^\+ /, "").replace(/^− /, "−") : "0";
}
/** The next of a row of numbers that look like chance, and a whole number below n made from it. */
export const next = (seed: number) => (seed * 48271) % 2147483647;
export const below = (seed: number, n: number) => Math.floor((seed / 2147483647) * n);
