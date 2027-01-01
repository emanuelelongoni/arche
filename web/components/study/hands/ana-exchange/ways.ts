// Ways that come close to the diagonal, waves that sink, and the quotients of two functions with nearly the same slope.

export type P = [number, number];
/** From (0,0) to (1,1) in n small copies of the way over the point p. */
export function zigzag([x, y]: P, n: number): P[] {
  const out: P[] = [[0, 0]];
  for (let k = 0; k < n; k++) out.push([(k + x) / n, (k + y) / n], [(k + 1) / n, (k + 1) / n]);
  return out;
}
/** The length of the way, the same for each n. */
export const long = ([x, y]: P) => Math.hypot(x, y) + Math.hypot(1 - x, 1 - y);
/** How far the way over p goes away from the diagonal. The n copies go away an n-th of it. */
export const off = ([x, y]: P) => Math.abs(y - x) / Math.SQRT2;

/** The wave sin(n^q x)/n^p: how high it is, and how steep. */
export const height = (p: number, n: number) => n ** -p;
export const steep = (p: number, q: number, n: number) => n ** (q - p);

/** Two differences f_m - f_n whose size is nowhere larger than 0.3, and the largest size of their slopes. */
export const GAPS = [
  { name: "the slopes are close", d: (x: number) => 0.3 * Math.sin(x), most: 0.3 },
  { name: "only the heights are close", d: (x: number) => 0.3 * Math.sin(9 * x), most: 2.7 },
];
export const quotient = (d: (x: number) => number, c: number, x: number) => (d(x) - d(c)) / (x - c);
