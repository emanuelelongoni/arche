import { gcd } from "./gf.ts";

/** The sizes that a class with more than one element may have, if the centre has q elements and the whole has q^n: one for each divisor d of n with 1 < d < n. */
export const sizes = (q: number, n: number) =>
  Array.from({ length: n }, (_, d) => d)
    .filter((d) => d > 1 && n % d === 0)
    .map((d) => ({ d, size: (q ** n - 1) / (q ** d - 1) }));
export const common = (q: number, n: number) => sizes(q, n).reduce((g, { size }) => gcd(g, size), 0);
/** How many elements the chosen numbers of classes leave over. Negative if there are too many. */
export const left = (q: number, n: number, taken: number[]) => sizes(q, n).reduce((s, { size }, i) => s - size * (taken[i] ?? 0), q ** n - q);
