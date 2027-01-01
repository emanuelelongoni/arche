// Integers and their remainders, for the tools on quotients of the integers.

export const upTo = (n: number) => Array.from({ length: Math.max(0, n) }, (_, i) => i);
/** The remainder from 0 to n - 1. */
export const mod = (a: number, n: number) => ((a % n) + n) % n;
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const lcm = (a: number, b: number) => (a && b ? Math.abs(a * b) / gcd(a, b) : 0);
/** Whether d divides n. Zero divides only itself. */
export const divides = (d: number, n: number) => (d ? n % d === 0 : n === 0);
export const divisors = (n: number) => upTo(n + 1).filter((d) => d > 0 && n % d === 0);
/** [g, u, v] with g = ua + vb the greatest common divisor. */
export function euclid(a: number, b: number): [number, number, number] {
  if (!b) return a < 0 ? [-a, -1, 0] : [a, a ? 1 : 0, 0];
  const [g, u, v] = euclid(b, a % b);
  return [g, v, u - Math.trunc(a / b) * v];
}
/** The inverse of a modulo n from 0 to n - 1, or null. Modulo 1 the only class is its own inverse. */
export function inverse(a: number, n: number): number | null {
  const [g, u] = euclid(mod(a, n), n);
  return g === 1 ? mod(u, n) : null;
}

/** The value of a polynomial with the coefficients c, the constant one first, modulo n. */
export const valueAt = (c: number[], x: number, n: number) => c.reduceRight((v, k) => mod(v * x + k, n), 0);

/** The field with the four elements 0, 1, a, a + 1, as the numbers 0 to 3: the bits are the coefficients of 1 and a. */
export const FOUR = ["0", "1", "a", "a + 1"];
export const timesFour = (x: number, y: number) => {
  const raw = (x & 1 ? y : 0) ^ (x & 2 ? y << 1 : 0);
  return raw & 4 ? raw ^ 7 : raw;
};
/** The value at an element of that field of a polynomial with coefficients modulo 2. */
export const valueInFour = (c: number[], x: number) => c.reduceRight((v, k) => timesFour(v, x) ^ mod(k, 2), 0);

/** Words for a sum with signs, as in 2·6 − 1·10. */
export const combine = (u: number, a: number, v: number, b: number) => `${minus(u)}·${a} ${v < 0 ? "−" : "+"} ${Math.abs(v)}·${b}`;
export const minus = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);
export const and = (o: (string | number)[], word = "and") => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} ${word} ${o.at(-1)}`);
const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
/** A polynomial in words, the highest power first. */
export function poly(c: number[], x = "X") {
  const terms = c.map((k, i) => [k, i]).filter(([k]) => k).reverse();
  if (!terms.length) return "0";
  return terms
    .map(([k, i], j) => {
      const size = Math.abs(k) === 1 && i ? "" : `${Math.abs(k)}`;
      return `${j ? (k < 0 ? " − " : " + ") : k < 0 ? "−" : ""}${size}${i ? x : ""}${i > 1 ? UP[i] : ""}`;
    })
    .join("");
}
