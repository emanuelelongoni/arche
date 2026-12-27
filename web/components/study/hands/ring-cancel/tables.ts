// Square tables of whole numbers, and their inverses in fractions.

export type Table = number[][];
export const unit = (n: number): Table => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => Number(i === j)));
export const times = (a: Table, b: Table): Table => a.map((r) => b[0].map((_, j) => r.reduce((s, x, k) => s + x * b[k][j], 0)));
export const minus = (a: Table, b: Table): Table => a.map((r, i) => r.map((x, j) => x - b[i][j]));
const without = (a: Table, i: number, j: number) => a.filter((_, r) => r !== i).map((r) => r.filter((_, c) => c !== j));
export const det = (a: Table): number => (a.length ? a[0].reduce((s, x, j) => s + (x ? (j % 2 ? -x : x) * det(without(a, 0, j)) : 0), 0) : 1);
/** The inverse as whole numbers `over` one denominator, or null. */
export function inverse(a: Table) {
  const d = det(a);
  return d ? { over: d, top: a.map((_, i) => a.map((_, j) => ((i + j) % 2 ? -1 : 1) * det(without(a, j, i)))) } : null;
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** A fraction in lowest terms, in plain text. */
export function fraction(top: number, over: number) {
  if (!top) return "0";
  const g = gcd(top, over) * Math.sign(over);
  const [t, o] = [top / g, over / g];
  return `${t < 0 ? "−" : ""}${Math.abs(t)}${o === 1 ? "" : `/${o}`}`;
}
/** A way along the arrows that comes back to its first point, as short as possible, or undefined. */
export function roundTrip(a: Table) {
  let ways = a.map((_, i) => [i]);
  for (let k = 0; k < a.length; k++) {
    ways = ways.flatMap((w) => a.flatMap((_, j) => (a[w.at(-1)!][j] && (j === w[0] || !w.includes(j)) ? [[...w, j]] : [])));
    const back = ways.find((w) => w[0] === w.at(-1));
    if (back) return back;
  }
}
/** All paths from i to j, if there is no round trip. */
export const paths = (a: Table, i: number, j: number): number[][] => [...(i === j ? [[i]] : []), ...a[i].flatMap((x, v) => (x ? paths(a, v, j).map((w) => [i, ...w]) : []))];
