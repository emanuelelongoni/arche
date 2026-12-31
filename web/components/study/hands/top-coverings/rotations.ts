/** Quaternions of length 1 as rotations of space, and the loop of two full turns that is pulled together. */
export type Q = [number, number, number, number];
export type V = [number, number, number];

/** The rotation that belongs to q, applied to v. */
export const rotate = ([a, b, c, d]: Q, [x, y, z]: V): V => [
  (a * a + b * b - c * c - d * d) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z,
  2 * (b * c + a * d) * x + (a * a - b * b + c * c - d * d) * y + 2 * (c * d - a * b) * z,
  2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a * a - b * b - c * c + d * d) * z,
];

/** One full turn about the x-axis: a path from 1 to −1. */
export const once = (s: number): Q => [Math.cos(Math.PI * s), Math.sin(Math.PI * s), 0, 0];

/** Two full turns, and for tau from 0 to π/2 smaller and smaller circles on the sphere through 1. */
export const twice = (tau: number, s: number): Q => {
  const [co, si] = [Math.cos(tau), Math.sin(tau)];
  const [x, y] = [co * Math.cos(2 * Math.PI * s), co * Math.sin(2 * Math.PI * s)];
  // centre sin²τ + sinτ cosτ j, first direction cosτ − sinτ j, second direction i
  return [si * si + x * co, y, si * co - x * si, 0];
};
