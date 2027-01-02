// f(x) = x + 2x² sin(1/x), with f(0) = 0. Its slope at 0 is 1, and it falls as close to 0 as one likes.

export const f = (x: number) => (x ? x + 2 * x * x * Math.sin(1 / x) : 0);
export const slope = (x: number) => (x ? 1 + 4 * x * Math.sin(1 / x) - 2 * Math.cos(1 / x) : 1);
function zero(a: number, b: number): number {
  const up = slope(b) > 0;
  for (let i = 0; i < 60; i++) {
    const m = (a + b) / 2;
    if (slope(m) > 0 === up) b = m;
    else a = m;
  }
  return (a + b) / 2;
}
/** The first whole number n for which the fall around 1/(2πn) lies between 0 and d, and where this fall begins and ends. */
export function fall(d: number): { n: number; from: number; to: number } {
  for (let n = 1; ; n++) {
    const c = 1 / (2 * Math.PI * n);
    const to = zero(c, 1 / (2 * Math.PI * (n - 0.5)));
    if (to < d) return { n, from: zero(c, 1 / (2 * Math.PI * (n + 0.5))), to };
  }
}
/** Places from d down to d/reach, close enough together to show each swing. */
export function places(d: number, reach = 12): number[] {
  const out: number[] = [];
  for (let u = 1 / d; u < reach / d; u += 0.25) out.push(1 / u);
  return [...out, d / reach, 0];
}
