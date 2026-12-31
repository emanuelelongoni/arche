/** The distance to the nearest integer. */
export const near = (u: number) => Math.abs(u - Math.round(u));
/** The sum of the zigzags, as far as it can be seen. */
export const T = (x: number, n = 24) => {
  let sum = 0;
  for (let k = 0; k < n; k++) sum += near(2 ** k * x) / 2 ** k;
  return sum;
};
/** The first n binary digits of p/q after the point, for safe integers 0 <= p < q and n >= 0. Where there are two expansions it is the one that ends in zeros. */
export function digits(p: number, q: number, n: number) {
  const out: number[] = [];
  let r = p;
  for (let i = 0; i < n; i++) {
    r *= 2;
    out.push(r >= q ? 1 : 0);
    if (r >= q) r -= q;
  }
  return out;
}
/** The slopes of the chords over the intervals that are left after 0, 1, 2, … halvings. */
export const slopes = (d: number[]) => d.reduce((s, b) => [...s, s[s.length - 1] + (b ? -1 : 1)], [0]);
/** A smooth curve through the heights, one for each hundredth: a sum of waves, and the greatest absolute value of its slope. This is 2π|a| + 4π|b|, reached at 0 or at 1/2, and both are among the places that are tried. */
export function wave(a: number, b: number) {
  const f = (x: number) => 0.5 + a * Math.sin(2 * Math.PI * x) + b * Math.sin(4 * Math.PI * x);
  const slope = (x: number) => 2 * Math.PI * a * Math.cos(2 * Math.PI * x) + 4 * Math.PI * b * Math.cos(4 * Math.PI * x);
  return { f, slope, most: Math.max(...Array.from({ length: 401 }, (_, i) => Math.abs(slope(i / 400)))) };
}
