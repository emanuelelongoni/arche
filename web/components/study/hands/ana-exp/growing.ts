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

const ROOT = Math.SQRT2;
/** A claim for the area after √2 days settles the area after m + n√2 days: 2^m · b^n. All such times from 0 to 3 with |n| ≤ N, in their order. */
export function cloud(b: number, N: number): Point[] {
  const out: Point[] = [];
  for (let n = -N; n <= N; n++) for (let m = Math.ceil(-n * ROOT - 1e-9); m + n * ROOT <= 3 + 1e-9; m++) out.push([m + n * ROOT, 2 ** m * b ** n]);
  return out.sort((p, q) => p[0] - q[0]);
}
/** The neighbours in time between which the area falls most, as a factor. Null: it never falls. */
export function retreat(dots: Point[]): [Point, Point] | null {
  let [worst, at] = [1 - 1e-12, 0];
  for (let i = 1; i < dots.length; i++) if (dots[i][1] / dots[i - 1][1] < worst) [worst, at] = [dots[i][1] / dots[i - 1][1], i];
  return at ? [dots[at - 1], dots[at]] : null;
}

/** All z = x + iy with |y| ≤ top whose value e^z has this length and this angle. */
export function places(length: number, angle: number, top: number): Point[] {
  const out: Point[] = [];
  for (let k = Math.ceil((-top - angle) / (2 * Math.PI)); angle + 2 * Math.PI * k <= top; k++) out.push([Math.log(length), angle + 2 * Math.PI * k]);
  return out;
}
/** e^(x + iy) */
export const exp = ([x, y]: Point): Point => [Math.exp(x) * Math.cos(y), Math.exp(x) * Math.sin(y)];

/** A number with as many decimals as it needs, at most n. */
export const short = (v: number, n = 2) => String(Number(v.toFixed(n))).replace("-", "−");
