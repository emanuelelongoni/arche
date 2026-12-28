// Sequences between 0 and 1, and what a closed interval with ends k/2^m contains of them.

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
const list: number[] = [];
let next = 2;
/** The fractions strictly between 0 and 1, listed by the size of the denominator. */
function fraction(n: number): number {
  for (; list.length < n; next++) for (let p = 1; p < next; p++) if (gcd(p, next) === 1) list.push(p / next);
  return list[n - 1];
}
export interface Row {
  name: string;
  /** The term with the number n = 1, 2, 3, … */
  x: (n: number) => number;
  /** How many terms lie from u to v, ends included. The ends are multiples of 1/2^m, m <= 10. */
  count: (u: number, v: number) => number;
}
const holds = (u: number, v: number, ...points: number[]) => points.some((p) => u <= p && p <= v);
/** By hand, for rows of which only the first terms can lie there. */
const first = (x: Row["x"], u: number, v: number, upTo: number) => Array.from({ length: upTo }, (_, i) => x(i + 1)).filter((y) => u <= y && y <= v).length;
const two = (n: number) => (n % 2 ? 1 / 3 + 1 / (3 * n) : 2 / 3 - 1 / (3 * n));
const three = (n: number) => [0, 1, 0.5][n % 3];
export const ROWS: Row[] = [
  // The terms run to 1/3 and to 2/3, which are never ends of the halves. Farther off than 1/3 · 2^-10 from these there are fewer than 1024.
  { name: "two crowds", x: two, count: (u, v) => (holds(u, v, 1 / 3, 2 / 3) ? Infinity : first(two, u, v, 1100)) },
  { name: "1, ½, ⅓, …", x: (n) => 1 / n, count: (u, v) => (u === 0 ? Infinity : Math.floor(1 / u + 1e-9) - Math.ceil(1 / v - 1e-9) + 1) },
  { name: "1, ½, 0, 1, ½, 0, …", x: three, count: (u, v) => (holds(u, v, 0, 0.5, 1) ? Infinity : 0) },
  { name: "all fractions", x: fraction, count: () => Infinity },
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
/** One term out of each half, always a later one: their numbers. Stops where there is none. */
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
