// The even string on [0, 1] with the speed 1, plucked at a to the height 1 and let go from rest.
// Places of the pluck and of the finger are counted in sixtieths, so that still points are found exactly.
export const PARTS = 60;
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** The place k / 60 in lowest terms. */
export const lowest = (k: number): [number, number] => [k / gcd(k, PARTS), PARTS / gcd(k, PARTS)];
/** Does the tone n stand still at k / 60? */
export const still = (n: number, k: number) => (n * k) % PARTS === 0;
/** The share of the tone n. */
export const share = (n: number, k: number) => {
  const a = k / PARTS;
  return still(n, k) ? 0 : (2 * Math.sin(n * Math.PI * a)) / (n * n * Math.PI ** 2 * a * (1 - a));
};
/** The tones up to N that are started at a and are left by a finger at b. */
export const left = (a: number, b: number, N: number) => Array.from({ length: N }, (_, i) => i + 1).filter((n) => still(n, b) && !still(n, a));
/** Nothing is left at all: every tone with a still point at b has one at a. */
export const silent = (a: number, b: number) => lowest(b)[1] % lowest(a)[1] === 0;

/** The plucked shape, continued beyond the walls: turned round each wall, with the period 2. */
export function endless(a: number, x: number): number {
  const s = (((x + 1) % 2) + 2) % 2 - 1;
  const v = Math.abs(s);
  return Math.sign(s) * (v <= a ? v / a : (1 - v) / (1 - a));
}
export const height = (a: number, x: number, t: number) => (endless(a, x + t) + endless(a, x - t)) / 2;
/** The speed of the string at x, away from the corners. */
export function speed(a: number, x: number, t: number): number {
  const d = 1e-7;
  return (height(a, x, t + d) - height(a, x, t - d)) / (2 * d);
}
