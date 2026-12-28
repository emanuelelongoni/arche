/** Sums of roofs: f(x) = s(x) + r s(2x) + r² s(4x) + …, where s(u) is the distance from u to the nearest whole number. */

/** The heights of f at the multiples of 1/2^level, by halving: a middle lies r^n/2 above the middle of its chord. They are exact up to rounding. */
export function heights(r: number, level: number): number[] {
  let h = [0, 0];
  for (let n = 0; n < level; n++) {
    const up = r ** n / 2;
    h = h.flatMap((v, i) => (i + 1 < h.length ? [v, (v + h[i + 1]) / 2 + up] : [v]));
  }
  return h;
}

/** All that one goes up and down with 2^m equal strides. */
export const climb = (r: number, m: number) => heights(r, m).reduce((sum, v, i, h) => sum + (i ? Math.abs(v - h[i - 1]) : 0), 0);

/** The greatest value of f(y) + σy for 0 ≤ y ≤ 1. By symmetry it is reached in the right half if σ ≥ 0, and over a half f is a line plus r times f itself. */
export function top(r: number, slope: number): number {
  let [sum, part, sigma] = [0, 1, slope];
  for (let k = 0; k < 90; k++) {
    if (sigma < 0) {
      sum += part * sigma;
      sigma = -sigma;
    }
    sum += (part * (1 + sigma)) / 2;
    sigma = (sigma - 1) / (2 * r);
    part *= r;
  }
  return sum + part * Math.max(0, sigma);
}

/** For each column of paper with squares of the side 1/2^n, the first and the last row that the curve needs. Over a cell the curve lies above its chord, so it is lowest at an end. */
export function columns(r: number, n: number): [number, number][] {
  const h = heights(r, n);
  return Array.from({ length: 2 ** n }, (_, j) => {
    const high = h[j] + r ** n * top(r, (h[j + 1] - h[j]) / r ** n);
    const first = Math.floor(Math.min(h[j], h[j + 1]) * 2 ** n + 1e-9);
    return [first, Math.max(first, Math.ceil(high * 2 ** n - 1e-9) - 1)];
  });
}
export const squares = (r: number, n: number) => columns(r, n).reduce((sum, [a, b]) => sum + b - a + 1, 0);

/** The box dimension of the curve. */
export const dimension = (r: number) => (r < 0.5 ? 1 : 2 + Math.log2(r));
