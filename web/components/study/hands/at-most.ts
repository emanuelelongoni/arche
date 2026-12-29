import { dec } from "./numbers.ts";

/** A bound with so many decimals, rounded up. But what lies above a decimal number by less than a millionth of the last place is
 * rounded down to it, for this much can come from calculating with fractions. So "at most" is true only where the exact value does
 * not lie so close above such a number. Check this for the values that a page can show. */
export const atMost = (v: number, n = 2) => dec(Math.ceil(v * 10 ** n - 1e-6) / 10 ** n, n);
