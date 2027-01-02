/** One law with one number to choose: the rate is the power p of the state, up to infinity or down to the place of rest 0. */

/** The time from a > 0 to infinity by x' = x^p. Infinite if p <= 1. */
export const lastDay = (p: number, a: number) => (p > 1 ? a ** (1 - p) / (p - 1) : Infinity);

/** The time from a > 0 down to 0 by x' = -x^p. Infinite if p >= 1. */
export const arrival = (p: number, a: number) => (p < 1 ? a ** (1 - p) / (1 - p) : Infinity);

/** The area under 1 / s^p between two positive places: the time between them. */
export const area = (p: number, a: number, b: number) => (p === 1 ? Math.log(b / a) : (b ** (1 - p) - a ** (1 - p)) / (1 - p));
