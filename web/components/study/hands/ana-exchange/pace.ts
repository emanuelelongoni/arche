// A jug with syrup and water, and functions on a set of places that all go to 0: at one pace or not.

/** The share of syrup in lowest terms. */
export function share(m: number, n: number): [number, number] {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  const g = gcd(m, m + n);
  return [m / g, (m + n) / g];
}
const tent = (n: number, x: number) => Math.max(0, n * x <= 1 ? n * x : 2 - n * x);
export interface Row {
  name: string;
  f: (n: number, x: number) => number;
  /** The first number, from which on the value at x stays below e. */
  here: (x: number, e: number) => number;
  /** The same for all places at once, or null if there is none. */
  all: ((e: number) => number) | null;
  /** Where to run, so that the value stays large. */
  run: (n: number) => [string, number];
}
const FIRST = 2;
/** Goes back from a late number, as long as the value at x stays below e. */
function settle(f: Row["f"], x: number, e: number, late: number): number {
  let n = Math.max(FIRST, late);
  while (n > FIRST && f(n - 1, x) < e - 1e-9) n--;
  return n;
}
export const ROWS: Row[] = [
  { name: "tents", f: tent, here: (x, e) => (x === 0 ? FIRST : settle(tent, x, e, Math.floor((2 - e) / x + 1e-9) + 1)), all: null, run: (n) => [`1/${n}`, 1] },
  {
    name: "tents that sink",
    f: (n, x) => (2 / n) * tent(n, x),
    here: (x, e) => settle((n, y) => (2 / n) * tent(n, y), x, e, Math.floor(2 / e + 1e-9) + 1),
    all: (e) => Math.max(FIRST, Math.floor(2 / e + 1e-9) + 1),
    run: (n) => [`1/${n}`, 2 / n],
  },
  {
    name: "xⁿ without the place 1",
    f: (n, x) => x ** n,
    here: (x, e) => {
      let n = FIRST;
      while (x ** n >= e) n++;
      return n;
    },
    all: null,
    run: (n) => [`${(0.9 ** (1 / n)).toFixed(4)}`, 0.9],
  },
];
