import { gcd } from "../numbers.ts";

/** The first k ≥ 0 for which m + ke is a number of the row a, a + b, a + 2b, … There is one if e and b have no common factor. */
export const meets = (m: number, e: number, a: number, b: number) => {
  for (let k = 0; k < b * (a + 2); k++) if (m + k * e >= a && (m + k * e - a) % b === 0) return k;
  return -1;
};
export const lcm = (a: number, b: number) => (a / gcd(a, b)) * b;
/** The smallest number that two rows have in common, or 0. */
export const shared = (a: number, b: number, c: number, d: number) => {
  for (let x = Math.max(a, c); x < Math.max(a, c) + lcm(b, d); x++) if ((x - a) % b === 0 && (x - c) % d === 0) return x;
  return 0;
};
