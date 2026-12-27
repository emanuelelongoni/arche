/** Landscapes with their lowest point at 0, and the time of a whole swing in them. The thing follows x'' = -V'(x). */
export interface Valley {
  v: (x: number) => number;
  /** V''(0). Not given where the landscape has a corner. */
  bend?: number;
}

/** V(x) = a x² / 2 + b x³ + c x⁴, the valley that the reader shapes. */
export const shaped = (a: number, b: number, c: number): Valley => ({ v: (x) => (a * x * x) / 2 + b * x ** 3 + c * x ** 4, bend: a });

export const SPRING: Valley = shaped(1, 0, 0);
export const THREAD: Valley = { v: (x) => 1 - Math.cos(x), bend: 1 };
export const FLAT: Valley = shaped(0, 0, 0.25);
export const CORNER: Valley = { v: (x) => Math.abs(x) };

/** The place on the other side where the thing turns, if it is let go at a > 0. Null if it does not come back within `far`. */
export function turn({ v }: Valley, a: number, far = 6) {
  const height = v(a);
  const STEPS = 6000;
  // On the way to the bottom and up again the landscape must stay below the height from which the thing was let go.
  for (let i = 1; i <= STEPS; i++) if (v(a - (a * i) / STEPS) >= height) return null;
  let from = 0;
  for (let i = 1; i <= STEPS; i++) {
    const x = (-far * i) / STEPS;
    if (v(x) < height) {
      from = x;
      continue;
    }
    let to = x;
    for (let k = 0; k < 60; k++) {
      const m = (from + to) / 2;
      if (v(m) < height) from = m;
      else to = m;
    }
    return to;
  }
  return null;
}

/** The time of a whole swing: twice the integral of dx / √(2 (V(a) - V(x))) from one turning place to the other. */
export function period(valley: Valley, a: number) {
  const b = turn(valley, a);
  if (b === null) return null;
  const height = valley.v(a);
  const N = 4000;
  let sum = 0;
  for (let i = 0; i < N; i++) {
    const u = ((i + 0.5) / N - 0.5) * Math.PI;
    sum += Math.cos(u) / Math.sqrt(2 * (height - valley.v((a + b) / 2 + ((a - b) / 2) * Math.sin(u))));
  }
  return sum * (Math.PI / N) * (a - b);
}

/**
 * How far out one may let go, so that no narrower swing differs from 2π / √V''(0) by more than the part `eps`. Looked for on
 * the widths 0.01, 0.02, ... up to `most`. Null where there is no spring at the bottom.
 */
export function keepsTime(valley: Valley, eps: number, most: number) {
  if (!valley.bend || valley.bend <= 0) return null;
  const T = (2 * Math.PI) / Math.sqrt(valley.bend);
  let good = 0;
  for (let i = 1; i <= Math.round(most * 100); i++) {
    const p = period(valley, i / 100);
    if (p === null || Math.abs(p / T - 1) > eps) return good;
    good = i / 100;
  }
  return good;
}
