// "Name a δ": for a function, an ε and the reader's δ, two points closer than δ whose values differ by ε, or null if δ is good for all points.

export interface Field {
  name: string;
  f: (x: number) => number;
  /** Does some δ serve for all points? */
  uniform: boolean;
  /** Two points closer than δ, with values that differ by ε, 0 < ε <= 1. n says which reciprocal or which root is meant. */
  beat: (eps: number, delta: number) => { x: number; y: number; n?: number } | null;
}
export const FIELDS: Field[] = [
  {
    name: "1/x on (0, 1]",
    f: (x) => 1 / x,
    uniform: false,
    beat: (e, d) => {
      let n = 1;
      while (e / (n * (n + e)) >= d) n++;
      return { x: 1 / n, y: 1 / (n + e), n };
    },
  },
  { name: "√x on [0, 1]", f: Math.sqrt, uniform: true, beat: (e, d) => (d > e * e ? { x: 0, y: e * e } : null) },
  {
    name: "x² on [0, 1]",
    f: (x) => x * x,
    uniform: true,
    beat: (e, d) => (d > 1 - Math.sqrt(1 - e) ? { x: 1, y: Math.sqrt(1 - e) } : null),
  },
  {
    name: "x² on the whole line",
    f: (x) => x * x,
    uniform: false,
    beat: (e, d) => {
      let n = 0;
      while (Math.sqrt(n * n + e) - n >= d) n++;
      return { x: n, y: Math.sqrt(n * n + e), n };
    },
  },
];
