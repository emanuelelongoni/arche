import { kept } from "../kit";

/** The reader's own clock, by its place in the list of primes, and the coefficients of ax² + by² = c. */
export const own = kept({ s: 2, a: 1, b: 1, c: 1 });
