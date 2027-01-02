// Polynomials and series as lists of coefficients, and what the readings on series compute with them.
import { binom, total } from "../comb-tally/count.ts";
import { upTo } from "../grp-permutations/perm.ts";

export const times = (a: number[], b: number[]) => upTo(a.length + b.length - 1).map((n) => total(a.map((x, i) => x * (b[n - i] ?? 0))));
/** A die as a polynomial. */
export const die = (faces: number[]) => upTo(Math.max(...faces) + 1).map((z) => faces.filter((f) => f === z).length);
export const ONE_DIE = [1, 2, 3, 4, 5, 6];
export const WANTED = times(die(ONE_DIE), die(ONE_DIE));
/** X, 1 + X, 1 + X + X² and 1 − X + X². */
export const FACTORS = [[0, 1], [1, 1], [1, 1, 1], [1, -1, 1]];
export const built = (often: number[]) => often.reduce((p, k, i) => upTo(k).reduce((q) => times(q, FACTORS[i]), p), [1]);
export const faces = (p: number[]) => p.flatMap((c, z) => Array<number>(Math.max(0, c)).fill(z));
const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
export const power = (n: number) => (n === 0 ? "" : n === 1 ? "X" : `X${[...String(n)].map((c) => SUP[+c]).join("")}`);
export const shown = (p: number[]) =>
  p
    .map((c, n) => (c ? `${c < 0 ? " − " : " + "}${Math.abs(c) === 1 && n ? "" : Math.abs(c)}${power(n)}` : ""))
    .join("")
    .replace(/^ \+ /, "")
    .replace(/^ − /, "−") || "0";

/** The numbers of rows of coins worth 0, 1, …, n. */
export function rows(coins: number[], n: number) {
  const a = [1];
  for (let i = 1; i <= n; i++) a.push(total(coins.map((c) => a[i - c] ?? 0)));
  return a;
}
/** a₀, a₁, … by the rule aₙ = aₙ₋₁ + aₙ₋₂. */
export function fibonacci(a: number, b: number, n: number) {
  const s = [a, b];
  while (s.length <= n) s.push(s.at(-1)! + s.at(-2)!);
  return s.slice(0, n + 1);
}
export const PHI = (1 + Math.sqrt(5)) / 2;
export const PSI = (1 - Math.sqrt(5)) / 2;
/** The solution that begins with a, b, as u · φⁿ + v · ψⁿ. */
export const parts = (a: number, b: number) => [(b - a * PSI) / Math.sqrt(5), (a * PHI - b) / Math.sqrt(5)];
/** a₀, then always c times the last one plus d. */
export const pushed = (a: number, c: number, d: number, n: number) => upTo(n).reduce((s) => [...s, c * s.at(-1)! + d], [a]);
/** ((1 + h)ⁿ − 1) / h, and n for h = 0. */
export const glass = (h: number, n: number) => total(upTo(n).map((k) => binom(n, k + 1) * h ** k));

export const bell = (n: number): number => (n ? total(upTo(n).map((k) => binom(n - 1, k) * bell(k))) : 1);
