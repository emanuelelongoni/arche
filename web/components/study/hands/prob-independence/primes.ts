/** Draws in which the numbers made of 2 and 3 are weighed by two chances alone: n = 2^a 3^b has the weight of 1 times x^a y^b, if 2 and 3 divide the number with the chances x and y. */
export type Point = { n: number; a: number; b: number };
export function made(upTo: number) {
  const out: Point[] = [];
  for (let b = 0, t = 1; t <= upTo; b++, t *= 3) for (let a = 0, n = t; n <= upTo; a++, n *= 2) out.push({ n, a, b });
  return out.sort((p, q) => p.n - q.n);
}
const NEAR = 1e-9;
/** How often the weight has to be halved, as a logarithm. */
export const depth = (p: Point, x: number, y: number) => -p.a * Math.log2(x) - p.b * Math.log2(y);

/** The numbers that are more likely than a smaller one, each with the least likely of the smaller ones. */
export function early(points: Point[], x: number, y: number) {
  const out: { n: number; than: number }[] = [];
  let low = points[0];
  for (const p of points) {
    if (depth(p, x, y) < depth(low, x, y) - NEAR) out.push({ n: p.n, than: low.n });
    else low = p;
  }
  return out;
}
/** Between which chances y has to lie, so that no number of the list is more likely than a smaller one. */
export function room(points: Point[], x: number) {
  let [least, most] = [0, Infinity];
  points.slice(1).forEach((q, i) => {
    const p = points[i];
    const [a, b] = [q.a - p.a, q.b - p.b];
    if (b > 0) least = Math.max(least, -a / b);
    if (b < 0) most = Math.min(most, a / -b);
  });
  return [x ** most, x ** least];
}
