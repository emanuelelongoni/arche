// Sequences between 0 and 1, and what a closed interval with ends k/2^m contains of them.

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** Numerator and denominator, in lowest terms. */
export type Exact = [number, number];
const lowest = (p: number, q: number): Exact => [p / gcd(p, q), q / gcd(p, q)];
const list: Exact[] = [];
let next = 2;
/** The fractions strictly between 0 and 1 in lowest terms, listed by the size of the denominator, and then of the numerator. */
function fraction(n: number): Exact {
  for (; list.length < n; next++) for (let p = 1; p < next; p++) if (gcd(p, next) === 1) list.push([p, next]);
  return list[n - 1];
}
/** An end k/2^m of an interval, as a fraction. */
export function end(u: number): Exact {
  let q = 1;
  while (!Number.isInteger(u * q)) q *= 2;
  return [u * q, q];
}
export interface Row {
  name: string;
  /** What the terms are, in words. */
  rule: string;
  /** The term with the number n = 1, 2, 3, …, as a fraction. */
  exact: (n: number) => Exact;
  /** The same as a decimal number. */
  x: (n: number) => number;
  /** For how many n = 1, 2, 3, … the term lies from u to v, ends included. Here 0 <= u < v <= 1, and the ends are multiples
   * of 1/2^m, m <= 10. For other intervals, a single point for example, the answer may be wrong. */
  count: (u: number, v: number) => number;
}
const holds = (u: number, v: number, ...points: number[]) => points.some((p) => u <= p && p <= v);
/** By hand, for rows of which only the first terms can lie there. */
const first = (x: Row["x"], u: number, v: number, upTo: number) => Array.from({ length: upTo }, (_, i) => x(i + 1)).filter((y) => u <= y && y <= v).length;
const value = ([p, q]: Exact) => p / q;
const two = (n: number) => lowest(n % 2 ? n + 1 : 2 * n - 1, 3 * n);
const three = (n: number): Exact => ([[0, 1], [1, 1], [1, 2]] as Exact[])[n % 3];
const row = (name: string, rule: string, exact: Row["exact"], count: Row["count"]): Row => ({ name, rule, exact, x: (n) => value(exact(n)), count });
export const ROWS: Row[] = [
  // The terms run to 1/3 and to 2/3. An end k/2^m is at least 1/(3 · 2^m) away from both. So if an interval contains neither, and
  // the term with the number n, which is 1/(3n) away from one of them, lies in it, then n <= 2^m <= 1024.
  row("two crowds", "For odd n the term is 1/3 + 1/(3n), and for even n it is 2/3 − 1/(3n).", two, (u, v) => (holds(u, v, 1 / 3, 2 / 3) ? Infinity : first((n) => value(two(n)), u, v, 1100))),
  row("1, ½, ⅓, …", "The term with the number n is 1/n.", (n) => [1, n], (u, v) => (u === 0 ? Infinity : Math.floor(1 / u + 1e-9) - Math.ceil(1 / v - 1e-9) + 1)),
  row("1, ½, 0, 1, ½, 0, …", "The same three numbers return for ever.", three, (u, v) => (holds(u, v, 0, 0.5, 1) ? Infinity : 0)),
  row("fractions between 0 and 1", "All fractions between 0 and 1, without 0 and 1, in lowest terms: first the one with the denominator 2, then those with 3, and so on, and for each denominator from the smallest to the largest.", fraction, () => Infinity),
];
export type Half = 0 | 1;
/** The intervals, from the whole one on. */
export const nest = (halves: Half[]) =>
  halves.reduce<[number, number][]>(
    (all, h) => {
      const [u, v] = all.at(-1)!;
      const m = (u + v) / 2;
      return [...all, h ? [m, v] : [u, m]];
    },
    [[0, 1]],
  );
/** One term out of each half, always a later one: their numbers. Only the terms before number 500000 are looked at, and it stops
 * where there is none among them. For the halves with infinitely many terms that the page offers, seven at most, this is enough. */
export function selected(row: Row, halves: Half[]): number[] {
  const out: number[] = [];
  let n = 0;
  for (const [u, v] of nest(halves).slice(1)) {
    let k = n + 1;
    while (k < 5e5 && !(u <= row.x(k) && row.x(k) <= v)) k++;
    if (k >= 5e5) break;
    out.push((n = k));
  }
  return out;
}
