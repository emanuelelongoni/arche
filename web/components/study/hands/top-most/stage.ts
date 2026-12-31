/** Sequences of functions on the interval from 0 to 1, and how long one has to wait at a point. */
export interface Row {
  name: string;
  f: (n: number, x: number) => number;
  limit: (x: number) => number;
  /** The least upper bound of |f_m(x) - f_n(x)| for m, n >= N. */
  rest: (N: number, x: number) => number;
}
const tent = (n: number, x: number) => Math.max(0, 1 - Math.abs(n * x - 1));
export const ROWS: Row[] = [
  { name: "the powers", f: (n, x) => x ** n, limit: (x) => (x === 1 ? 1 : 0), rest: (N, x) => (x === 1 ? 0 : x ** N) },
  {
    name: "a tent that runs to 0",
    f: tent,
    limit: () => 0,
    // The tents are 0 at x from n = 2/x on. The highest value from N on is taken beside 1/x, if N is not beyond it.
    rest: (N, x) => {
      if (x <= 0) return 0;
      const top = 1 / x;
      const near = [N, Math.floor(top + 1e-9), Math.ceil(top - 1e-9)].filter((n) => n >= N);
      return Math.max(...near.map((n) => tent(n, x)));
    },
  },
  { name: "powers that get flat", f: (n, x) => x ** n / n, limit: () => 0, rest: (N, x) => x ** N / N },
];
export const MOST = 400;
/** The first stage that is good enough at x for this error, or 0 if it comes later than MOST. Meant for the values of the tool: x a multiple of 1/400 and errors from 1 to 50 hundredths. The 1e-12 only allows for rounding. */
export function wait(row: Row, x: number, error: number) {
  for (let N = 1; N <= MOST; N++) if (row.rest(N, x) <= error + 1e-12) return N;
  return 0;
}
