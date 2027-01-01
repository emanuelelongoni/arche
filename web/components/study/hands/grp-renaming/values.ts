/** A formula made of products of two unknowns. A term [a, b, 1] is the product of the two, [a, b, 2] has the square of b. */
export type Term = [number, number, 1 | 2];

const orders = (l: number[]): number[][] => (l.length ? l.flatMap((a) => orders(l.filter((b) => b !== a)).map((r) => [a, ...r])) : [[]]);
const key = (f: Term[]) =>
  f
    .map(([a, b, k]) => (k === 1 && a > b ? `${b}${a}1` : `${a}${b}${k}`))
    .sort()
    .join(" ");
/** The different formulas that arise when the n unknowns change places, the given one first. */
export function values(f: Term[], n: number): Term[][] {
  const seen = new Map<string, Term[]>([[key(f), f]]);
  for (const p of orders(Array.from({ length: n }, (_, i) => i))) {
    const g = f.map(([a, b, k]): Term => [p[a], p[b], k]);
    if (!seen.has(key(g))) seen.set(key(g), g);
  }
  return [...seen.values()];
}
export const divisors = (n: number) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
/** Touching two points in turn: first the product, then the square on the second, then nothing. */
export function touch(f: Term[], a: number, b: number): Term[] {
  const i = f.findIndex(([c, d]) => (c === a && d === b) || (c === b && d === a));
  if (i < 0) return [...f, [a, b, 1]];
  if (f[i][2] === 1) return f.map((t, j) => (j === i ? [a, b, 2] : t));
  return f.filter((_, j) => j !== i);
}
