/** An element of the quaternion group: a sign, and 0, 1, 2, 3 for 1, i, j, k. */
export type Q = [1 | -1, number];
export const times = ([s, x]: Q, [t, y]: Q): Q => {
  if (!x || !y) return [(s * t) as 1 | -1, x || y];
  if (x === y) return [(-s * t) as 1 | -1, 0];
  // round the circle i, j, k the sign is plus
  return [(s * t * ((y - x + 3) % 3 === 1 ? 1 : -1)) as 1 | -1, 6 - x - y];
};
export const say = ([s, x]: Q) => (s < 0 ? "−" : "") + "1ijk"[x];
export const EIGHT: Q[] = [0, 1, 2, 3].flatMap((x) => [[1, x], [-1, x]] as Q[]);

/** The group with a of order m, b outside and b² = aᵗ, if b reverses a. The products b·(b·b) and (b·b)·b as powers of a in front of b. */
export const twoWays = (m: number, t: number) => [(m - (t % m)) % m, t % m] as const;
