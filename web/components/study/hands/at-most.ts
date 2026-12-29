import { dec } from "./numbers.ts";

/** A bound with so many decimals, rounded up, so that "at most" stays true. A millionth of the last place is not counted, for
 * this much can come from calculating with fractions. So use it only where the exact value does not lie so close above such a number. */
export const atMost = (v: number, n = 2) => dec(Math.ceil(v * 10 ** n - 1e-6) / 10 ** n, n);
