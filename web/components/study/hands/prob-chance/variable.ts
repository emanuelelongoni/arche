// A variable on the six sides of a fair die, and a second one with the same law.

/** How many of the outcomes go to each value, in increasing order of the values. */
export function law(x: number[]) {
  const n = new Map<number, number>();
  for (const v of x) n.set(v, (n.get(v) ?? 0) + 1);
  return [...n].map(([value, many]) => ({ value, many })).sort((a, b) => a.value - b.value);
}

const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));

/** How many variables on these outcomes have the law of x. */
export const alike = (x: number[]) => law(x).reduce((n, l) => n / factorial(l.many), factorial(x.length));

/** The same numbers, so that the largest meets the smallest. */
export function opposed(x: number[]) {
  const order = x.map((_, i) => i).sort((a, b) => x[a] - x[b] || a - b);
  const y = Array<number>(x.length);
  order.forEach((i, r) => (y[i] = x[order[x.length - 1 - r]]));
  return y;
}

/** Some orders in which to hand out the six numbers again, one for each press of the button. */
const ORDERS = ["241653", "315264", "654321", "426135", "162543", "531642", "263451"].map((s) => [...s].map((c) => Number(c) - 1));
export const mixed = (x: number[], turn: number) => ORDERS[turn % ORDERS.length].map((i) => x[i]);
