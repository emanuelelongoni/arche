/** What the lengths of the cycles say about even renamings. A point that stays has the length 1. */
export const sum = (l: number[]) => l.reduce((a, b) => a + b, 0);
export const isEven = (l: number[]) => l.filter((k) => k % 2 === 0).length % 2 === 0;
/** Something odd that goes unnoticed: a cycle of even length, or two of the same length. Null if there is nothing. */
export function unnoticed(l: number[]): { one: number } | { two: [number, number] } | null {
  const one = l.findIndex((k) => k % 2 === 0);
  if (one >= 0) return { one };
  for (let j = 1; j < l.length; j++) {
    const i = l.indexOf(l[j]);
    if (i < j) return { two: [i, j] };
  }
  return null;
}
/** Exchanges that turn each circle round by the reflection that fixes its first point, and on a circle of even length the opposite point too. */
export const exchanges = (l: number[]) => sum(l.map((k) => Math.ceil(k / 2) - 1));
const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));
/** How many permutations have this shape. */
export function shapes(l: number[]) {
  const times = new Map<number, number>();
  l.forEach((k) => times.set(k, (times.get(k) ?? 0) + 1));
  let z = 1;
  times.forEach((m, k) => (z *= k ** m * factorial(m)));
  return Math.round(factorial(sum(l)) / z);
}
