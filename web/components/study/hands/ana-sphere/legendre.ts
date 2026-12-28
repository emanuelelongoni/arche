/** Legendre's polynomials, and what a round window sees of them. The window with the angle a reaches down from its centre to the height c = cos a. */

export function legendre(l: number, t: number): number {
  let [before, now] = [0, 1];
  for (let k = 0; k < l; k++) [before, now] = [now, ((2 * k + 1) * t * now - k * before) / (k + 1)];
  return now;
}

/** The integral of P_l from c to 1. */
export const above = (l: number, c: number) => (l ? (legendre(l - 1, c) - legendre(l + 1, c)) / (2 * l + 1) : 1 - c);

/** The number by which the window multiplies every pattern of order l. */
export const factor = (l: number, c: number) => above(l, c) / (1 - c);

/** Where g is 0 between a and b, from below: g changes its sign at each of its zeros, and no two of them are closer than the grid. */
function zeros(g: (t: number) => number, a: number, b: number): number[] {
  const found: number[] = [];
  const n = 400;
  for (let i = 0; i < n; i++) {
    let [lo, hi] = [a + ((b - a) * i) / n, a + ((b - a) * (i + 1)) / n];
    if (g(lo) * g(hi) >= 0) continue;
    for (let k = 0; k < 60; k++) {
      const mid = (lo + hi) / 2;
      if (g(lo) * g(mid) <= 0) hi = mid;
      else lo = mid;
    }
    found.push((lo + hi) / 2);
  }
  return found;
}

/** The heights at which the round pattern of order l is 0, from below. The bounds are not symmetric, so that the zero at the height 0 lies inside a cell. */
export const borders = (l: number) => zeros((t) => legendre(l, t), -1, 1.001);

/** The windows not larger than a half globe that miss order l, by the angle in degrees, the largest first. */
export const blind = (l: number) => (l < 2 ? [] : zeros((c) => above(l, c), -0.001, 0.9995).map((c) => (Math.acos(Math.abs(c) < 1e-9 ? 0 : c) * 180) / Math.PI));
