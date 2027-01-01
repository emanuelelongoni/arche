// Growing by equal factors, strips that multiply, the two sums for cosine and sine, and interest from the side.
export type Point = [number, number];

/** The factor of one day, if the area is y after x days and was 1 at the beginning. */
export const factor = (x: number, y: number) => y ** (1 / x);
/** The time after which the area is doubled, or halved if it shrinks. Null: it does neither. */
export const doubling = (a: number) => (a === 1 ? null : Math.abs(Math.LN2 / Math.log(a)));

/** The marks of a strip from 1 to 10, with their size: 2 for whole numbers, 1 for halves, 0 for tenths. */
export function marks(): { n: number; size: number }[] {
  const out = [];
  for (let k = 10; k <= 100; k++) out.push({ n: k / 10, size: k % 10 === 0 ? 2 : k % 5 === 0 ? 1 : 0 });
  return out;
}

/** The first n terms of the sums for (cos t, sin t), taken together: 1, then t for the sine, then −t²/2 for the cosine, … */
export function partial(t: number, n: number): Point {
  let [c, s, term] = [0, 0, 1];
  for (let k = 0; k < n; k++) {
    const v = (k % 4 < 2 ? 1 : -1) * term;
    if (k % 2) s += v;
    else c += v;
    term *= t / (k + 1);
  }
  return [c, s];
}
/** Up to which time the sums of n terms stay within d of the point on the circle. */
export function faithful(n: number, d: number, step = 0.01) {
  let t = 0;
  while (Math.hypot(partial(t, n)[0] - Math.cos(t), partial(t, n)[1] - Math.sin(t)) <= d) t += step;
  return t - step;
}

/** The coin after 0, 1, …, n payments of imaginary interest in the time t. */
export function coins(t: number, n: number): Point[] {
  const out: Point[] = [[1, 0]];
  for (let k = 0; k < n; k++) {
    const [x, y] = out[k];
    out.push([x - (y * t) / n, y + (x * t) / n]);
  }
  return out;
}
/** Length and angle in radians of the coin at the end. */
export const last = (t: number, n: number) => ({ length: (1 + (t * t) / (n * n)) ** (n / 2), angle: n * Math.atan(t / n) });
