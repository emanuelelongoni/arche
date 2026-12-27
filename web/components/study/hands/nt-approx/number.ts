// Irrational numbers to sixty places, and their continued fractions, for the tools about approximation. No React here.
import { table } from "../nt-digits/digits.ts";

const PLACES = 60n;
export const ONE = 10n ** PLACES;
const root = (n: bigint) => {
  let x = 1n << BigInt((n.toString(2).length >> 1) + 1);
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
};
const given = (whole: string, rest: string) => BigInt(whole + rest.slice(0, Number(PLACES)));
/** The number as an integer, multiplied by ONE. */
export const NUMBERS: { name: string; v: bigint }[] = [
  { name: "π", v: given("3", "141592653589793238462643383279502884197169399375105820974944592") },
  { name: "e", v: given("2", "718281828459045235360287471352662497757247093699959574966967628") },
  { name: "the golden number", v: (ONE + root(5n * ONE * ONE)) / 2n },
  { name: "log₂ 3⁄2", v: given("0", "584962500721156181453738943947816508759814407692481060455752655") },
];
export const sqrt = (n: number) => root(BigInt(n) * ONE * ONE);
/** The first digits of the continued fraction. The last places of v are not exact, so only a few digits are asked for. */
export function digits(v: bigint, n: number) {
  let [a, b] = [v, ONE];
  return Array.from({ length: n }, () => {
    const q = a / b;
    [a, b] = [b, a - q * b];
    return Number(q);
  });
}
/** |qα − p| for the nearest integer p, and that p. */
export function near(v: bigint, q: number) {
  const x = BigInt(q) * v;
  const p = (x + ONE / 2n) / ONE;
  const d = x - p * ONE;
  return { p: Number(p), d: Number(d < 0n ? -d : d) / Number(ONE), above: d < 0n };
}
export const convergents = (v: bigint, n: number) => table(digits(v, n));
/** The two ends between which all irrational numbers lie whose first digits are these. */
export function between(d: number[]): [number, number] {
  const { p, q } = table(d).at(-1)!;
  const { p: u, q: w } = table(d).at(-2) ?? { p: 1, q: 0 };
  const ends = [p / q, (p + u) / (q + w)];
  return [Math.min(...ends), Math.max(...ends)];
}
