/** Three open arcs that cover a ring of 360 degrees. In the order around the ring the ends are a1, b0, a2, b1, a0, b2, and the place 0 lies in the first arc. */
export type Ends = [number, number, number, number, number, number];

const both = (x: number, a: number, b: number) => (x > a && x < b ? Math.min(x - a, b - x) : 0);

/** The distances of the place x (from 0 to 360) from the outside of each arc. */
export const depth = ([a1, b0, a2, b1, a0, b2]: Ends, x: number) => [Math.max(both(x, a0 - 360, b0), both(x, a0, b0 + 360)), both(x, a1, b1), both(x, a2, b2)];

/** The weights: cut off at half of the greatest depth, and then divided by their sum. */
export function weights(ends: Ends, x: number) {
  const a = depth(ends, x);
  const top = Math.max(...a);
  const b = a.map((v) => Math.max(0, v - top / 2));
  const sum = b.reduce((s, v) => s + v, 0);
  return b.map((v) => v / sum);
}

/** f[k][i] for a table c01, c12, c02 of whole numbers. */
export const table = ([p, q, r]: number[]) => [
  [0, p, r],
  [-p, 0, q],
  [-r, -q, 0],
];

/** The average that corrects the table over arc i, at a place x of this arc. */
export const average = (ends: Ends, c: number[], i: number, x: number) => {
  const f = table(c);
  return weights(ends, x).reduce((s, w, k) => s + (w ? w * f[k][i] : 0), 0);
};

/** How often the direction turns that the averages have in common. */
export const turns = ([p, q, r]: number[]) => r - p - q;
