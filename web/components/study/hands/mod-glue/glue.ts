import { gcd } from "../numbers.ts";

export const mod = (a: number, m: number) => ((a % m) + m) % m;

/** The greatest common divisor of a and m, and m for a = 0. */
export const common = (a: number, m: number) => gcd(a, m) || m;

/** The points with whole coordinates between (0, 0) and (a, m), both ends left out. */
export const between = (a: number, m: number) => {
  const g = common(a, m);
  return Array.from({ length: g - 1 }, (_, j) => [((j + 1) * a) / g, ((j + 1) * m) / g]);
};

/** ℤ ⊕ ℤ/g in words. */
export const groupName = (g: number) => (g === 1 ? "ℤ" : `ℤ ⊕ ℤ/${g}`);

/** The points (height, k) over ℤ/m with the heights ka/m + n from 0 up to `top`, sorted into staircases. */
export function strands(a: number, m: number, top: number) {
  const g = common(a, m);
  const d = m / g;
  let step = 0;
  while (mod(step * (a / g), d) !== 1 % d) step++;
  return Array.from({ length: g }, (_, j) => Array.from({ length: Math.floor(top * d + 1e-9) + 1 }, (_, i) => ({ h: i / d, k: mod(j * d + i * step, m) })));
}

export type M2 = [number, number, number, number];
export const times = (p: M2, q: M2): M2 => [p[0] * q[0] + p[1] * q[2], p[0] * q[1] + p[1] * q[3], p[2] * q[0] + p[3] * q[2], p[2] * q[1] + p[3] * q[3]];
export const minus = (p: M2, q: M2) => p.map((v, i) => v - q[i]) as M2;
export const trace = (p: M2) => p[0] + p[3];
/** The corner after a shear with Y. */
export const cleared = (A: M2, B: M2, X: M2, Y: M2) => minus(X, minus(times(A, Y), times(Y, B)));

const N: M2 = [0, 1, 0, 0];
/** Three pairs of blocks with a corner. `stays` are the Z with ZA = BZ whose traces no shear changes. */
export const CASES: { A: M2; B: M2; X: M2; stays: { name: string; Z: M2 }[] }[] = [
  { A: [1, 1, 0, 1], B: [0, 1, 0, 0], X: [2, -1, 1, 3], stays: [] },
  { A: N, B: N, X: [1, 2, 0, -1], stays: [{ name: "a + d", Z: [1, 0, 0, 1] }, { name: "c", Z: N }] },
  { A: N, B: N, X: [2, 1, 0, 1], stays: [{ name: "a + d", Z: [1, 0, 0, 1] }, { name: "c", Z: N }] },
];

/** The three signs a², b², [a, b] of a central extension of the group of four elements by {1, z}. */
export type Signs = [number, number, number];
export const middle = ([p, q, c]: Signs) => (c ? (p && q ? "quaternion group" : "symmetries of a square") : p || q ? "ℤ/4 ⊕ ℤ/2" : "ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2");

/** e over the top of three layers, with 2e in the lower two. For `clock` these are ℤ/4, otherwise the pairs. */
export function tower(clock: boolean, v: number) {
  const upper = clock ? v % 2 === 1 : v >= 2;
  const four = clock ? (2 * v) % 4 : 0;
  return { upper, four, name: four ? "ℤ/8" : clock || v ? "ℤ/4 ⊕ ℤ/2" : "ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2" };
}
