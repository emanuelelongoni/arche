import { dec } from "./numbers.ts";

/** A bound with so many decimals, rounded up, so that "at most" stays true. */
export const atMost = (v: number, n = 2) => dec(Math.ceil(v * 10 ** n - 1e-6) / 10 ** n, n);
