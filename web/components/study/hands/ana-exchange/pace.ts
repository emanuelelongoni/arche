// A jug with syrup and water, and functions on a set of places that all go to 0: at one pace or not.
// The places x are hundredths from 0 to 1 (below 1 for the powers), the heights e are 0.1, 0.2, …, 0.9, and the functions begin with number 2.

/** The share of syrup in lowest terms, for whole numbers m and n from 1 on. */
export function share(m: number, n: number): [number, number] {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  const g = gcd(m, m + n);
  return [m / g, (m + n) / g];
}
const tent = (n: number, x: number) => Math.max(0, n * x <= 1 ? n * x : 2 - n * x);
/** A hundred times the height of the tent at x = X/100, a whole number. So a height can be compared without rounding. */
const tent100 = (n: number, x: number) => Math.max(0, Math.min(n * Math.round(100 * x), 200 - n * Math.round(100 * x)));
const tenths = (e: number) => Math.round(10 * e);
export interface Row {
  name: string;
  f: (n: number, x: number) => number;
  /** Is the value at x smaller than e? Exact for x in hundredths and e in tenths. The value e itself does not count. */
  low: (n: number, x: number, e: number) => boolean;
  /** Where the graph has its corners. Without it the graph is curved and drawn from samples. */
  corners?: (n: number) => number[];
  /** The first number, from which on the value at x stays below e. */
  here: (x: number, e: number) => number;
  /** The same for all places at once, or null if there is none. */
  all: ((e: number) => number) | null;
  /** Where to run along with the function number n, and the value there: the top of the tent, or the place where the power is 0.9. */
  run: (n: number) => [string, number];
}
/** The numbers begin here, on the page too. */
const FIRST = 2;
/** Goes back from a late number, as long as the value at x stays below e. The value must be below e from `late` on. For x > 0 a tent is at least e
 * exactly if e <= nx <= 2 - e, so it is below e for all n > (2 - e)/x. For the tents that sink the number for all places serves. */
function settle(low: Row["low"], x: number, e: number, late: number): number {
  let n = Math.max(FIRST, late);
  while (n > FIRST && low(n - 1, x, e)) n--;
  return n;
}
const lowTent: Row["low"] = (n, x, e) => tent100(n, x) < 10 * tenths(e);
const lowSunk: Row["low"] = (n, x, e) => 2 * tent100(n, x) < 10 * n * tenths(e);
const corners = (n: number) => [0, 1 / n, 2 / n, 1];
/** (2/n) t_n is smaller than e everywhere exactly if n > 2/e. */
const allSunk = (e: number) => Math.max(FIRST, Math.floor(20 / tenths(e)) + 1);
export const ROWS: Row[] = [
  {
    name: "tents",
    f: tent,
    low: lowTent,
    corners,
    here: (x, e) => (x === 0 ? FIRST : settle(lowTent, x, e, Math.floor((200 - 10 * tenths(e)) / Math.round(100 * x)) + 1)),
    all: null,
    run: (n) => [`1/${n}`, 1],
  },
  {
    name: "tents that sink",
    f: (n, x) => (2 / n) * tent(n, x),
    low: lowSunk,
    corners,
    here: (x, e) => settle(lowSunk, x, e, allSunk(e)),
    all: allSunk,
    run: (n) => [`1/${n}`, 2 / n],
  },
  {
    name: "xⁿ without the place 1",
    f: (n, x) => x ** n,
    // For x in hundredths below 1 and n from 2 on, a power is never one of the heights 0.1, …, 0.9, and none is close enough for rounding to matter.
    low: (n, x, e) => x ** n < e,
    here: (x, e) => {
      let n = FIRST;
      while (x ** n >= e) n++;
      return n;
    },
    all: null,
    run: (n) => [`${(0.9 ** (1 / n)).toFixed(4)}`, 0.9],
  },
];
