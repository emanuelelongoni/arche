// Newton's method for (z + 1)(z - 1) in the plane, and w = (z + 1)/(z - 1), which each step squares.

export type Z = [number, number];
export const quotient = ([ax, ay]: Z, [bx, by]: Z): Z => {
  const n = bx * bx + by * by;
  return [(ax * bx + ay * by) / n, (ay * bx - ax * by) / n];
};
/** z -> (z + 1/z)/2. Not defined at 0. */
export const step = (z: Z): Z => {
  const [u, v] = quotient([1, 0], z);
  return [(z[0] + u) / 2, (z[1] + v) / 2];
};
export const size = ([x, y]: Z) => Math.hypot(x, y);
export const w = ([x, y]: Z): Z => quotient([x + 1, y], [x - 1, y]);
/** The points from z on, at most n steps. It ends early at 0, where no step can be made. */
export function walk(z: Z, n: number): Z[] {
  const out = [z];
  while (out.length <= n && size(out.at(-1)!) > 0) out.push(step(out.at(-1)!));
  return out;
}
