// Three methods for 1 + z + z² + ..., and a whole number in eight binary digits.

/** The average of the first n partial sums, z not 1. */
export const averages = (z: number, n: number) => (1 - (z * (1 - z ** n)) / (n * (1 - z))) / (1 - z);
/** The power series at x, or null where it has no value. */
export const powers = (z: number, x: number) => (Math.abs(z * x) < 1 ? 1 / (1 - z * x) : null);
/** The average with the hump e^(-t) t^n/n!. */
export const hump = (z: number, t: number) => (1 - z * Math.exp((z - 1) * t)) / (1 - z);

/** Digits from the right: number 0 counts 1, number 1 counts 2, ... */
export const plainly = (bits: boolean[]) => bits.reduce((s, b, k) => s + (b ? 2 ** k : 0), 0);
/** As the machine reads it: the first digit from the left counts negative. */
export const signed = (bits: boolean[]) => plainly(bits) - (bits.at(-1) ? 2 ** bits.length : 0);
/** One more. What is carried over the left end falls out. */
export const more = (bits: boolean[]) => {
  const v = (plainly(bits) + 1) % 2 ** bits.length;
  return bits.map((_, k) => Math.floor(v / 2 ** k) % 2 === 1);
};

/** The partial sum number n (from 0) of 1 + z + z² + ..., z not 1. */
export const partial = (z: number, n: number) => (1 - z ** (n + 1)) / (1 - z);
/** The table with only two weights in each row: p for the partial sum number n, 1 - p for the next one. */
export const two = (z: number, p: number, n: number) => p * partial(z, n) + (1 - p) * partial(z, n + 1);
