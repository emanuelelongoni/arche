export const bill = (a: number[], b: number[]) => a.reduce((s, x, i) => s + x * b[i], 0);

const up = (v: number[]) => [...v].sort((x, y) => x - y);
/** The least and the greatest sum of products over all pairings. */
export const extremes = (a: number[], b: number[]) => [bill(up(a), up(b).reverse()), bill(up(a), up(b))] as const;

/** The first pair of places whose exchange makes the sum larger, if there is one. */
export function better(a: number[], b: number[]) {
  for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) if ((a[j] - a[i]) * (b[i] - b[j]) > 0) return [i, j] as const;
  return null;
}

/** The size of a list of numbers at least 0, measured with the exponent p. */
export function size(a: number[], p: number) {
  const top = Math.max(...a);
  return top && top * a.reduce((s, x) => s + (x / top) ** p, 0) ** (1 / p);
}
/** The exponent that fits to p > 1. */
export const fits = (p: number) => p / (p - 1);
/** The pair of size 1 in the direction t, from 0 (all on the first) to 1 (all on the second). */
export function partner(t: number, q: number) {
  const d = [Math.cos((t * Math.PI) / 2), t === 1 ? 1 : Math.sin((t * Math.PI) / 2)];
  if (t === 1) d[0] = 0;
  const s = size(d, q);
  return d.map((x) => x / s);
}
/** The best pair of size 1 for a pair a of positive numbers. */
export function best(a: number[], p: number) {
  const s = size(a, p);
  return a.map((x) => (x / s) ** (p - 1));
}
