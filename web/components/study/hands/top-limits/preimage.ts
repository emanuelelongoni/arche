// A function on the line that is straight between five knots and constant outside, perhaps torn at the middle one.

/** Heights at the places 0 to 4. If it is torn, `after` is the height just to the right of the place 2, and the value there is `at[2]`. */
export interface Curve {
  at: number[];
  after: number;
  torn: boolean;
}
export const value = (c: Curve, x: number) => {
  if (x <= 0) return c.at[0];
  if (x >= 4) return c.at[4];
  const i = c.torn && x > 2 ? Math.floor(x) : Math.min(Math.floor(x), 3);
  const from = c.torn && i === 2 && x > 2 ? c.after : c.at[i];
  return x === i ? c.at[i] : from + (c.at[i + 1] - from) * (x - i);
};
/** The value to which f(t) tends when t comes to x from the right, or from the left. */
export const beside = (c: Curve, x: number, right: boolean) => (right && x === 2 && c.torn ? c.after : value(c, x));

export interface Piece {
  from: number;
  to: number;
  /** Do the ends belong to it? */
  first: boolean;
  last: boolean;
}
/** All x with lo < f(x) < hi, as intervals from left to right. The rays go to −∞ and ∞. */
export function preimage(c: Curve, lo: number, hi: number): Piece[] {
  const inside = (v: number) => lo < v && v < hi;
  const cuts = new Set([0, 1, 2, 3, 4]);
  for (let i = 0; i < 4; i++) {
    const [p, q] = [beside(c, i, true), c.at[i + 1]];
    for (const h of [lo, hi]) if ((p - h) * (q - h) < 0) cuts.add(i + (h - p) / (q - p));
  }
  const xs = [...cuts].sort((a, b) => a - b);
  // Each cut and each open interval between two cuts lies in the preimage as a whole or not at all.
  const parts = [{ from: -Infinity, to: xs[0], point: false, in: inside(c.at[0]) }];
  xs.forEach((x, i) => {
    const next = xs[i + 1] ?? Infinity;
    parts.push({ from: x, to: x, point: true, in: Number.isInteger(x) && inside(value(c, x)) });
    parts.push({ from: x, to: next, point: false, in: inside(value(c, next === Infinity ? x + 1 : (x + next) / 2)) });
  });
  const out: Piece[] = [];
  let open: Piece | null = null;
  for (const p of parts) {
    if (!p.in) open = null;
    else if (open) Object.assign(open, { to: p.to, last: p.point });
    else out.push((open = { from: p.from, to: p.to, first: p.point, last: p.point }));
  }
  return out;
}
