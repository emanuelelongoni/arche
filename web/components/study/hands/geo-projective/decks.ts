import { gcd } from "../nt-division/whole.ts";

/** The table of the remainders of mx + y modulo n: rows x, columns y. */
export const table = (n: number, m: number) => Array.from({ length: n }, (_, x) => Array.from({ length: n }, (_, y) => (m * x + y) % n));
/** Two such tables laid on each other: is each a Latin square, and how many different pairs are there. */
export function overlay(n: number, m: number, k: number) {
  const [a, b] = [table(n, m), table(n, k)];
  const pairs = new Set(a.flatMap((r, x) => r.map((v, y) => v * n + b[x][y])));
  return { a, b, latin: [m, k].map((s) => gcd(s, n) === 1), pairs: pairs.size, all: pairs.size === n * n };
}

/** The seven cards with three pictures, and what the squares of the sums come to. */
export const CARDS = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]];
export function sums(x: number[]) {
  const cards = CARDS.map((c) => c.reduce((s, i) => s + x[i], 0));
  const w = x.reduce((s, v) => s + v, 0);
  const sq = (v: number[]) => v.reduce((s, a) => s + a * a, 0);
  return { cards, w, left: sq(cards), squares: sq(x), right: 2 * sq(x) + w * w };
}

const base = (n: number) => {
  let p = 2;
  while (n % p) p++;
  let k = 0;
  for (; n % p === 0; n /= p) k++;
  return n === 1 ? { p, k } : null;
};
/** What is known of a deck with n + 1 pictures on each card, n at least 2. */
export function order(n: number) {
  const power = base(n);
  let two: [number, number] | null = null;
  for (let a = Math.floor(Math.sqrt(n)); a >= 0 && !two; a--) {
    const b = Math.round(Math.sqrt(n - a * a));
    if (a * a + b * b === n) two = [a, b];
  }
  const asks = n % 4 === 1 || n % 4 === 2;
  const verdict = power ? ("field" as const) : asks && !two ? ("excluded" as const) : n === 10 ? ("computer" as const) : ("open" as const);
  return { cards: n * n + n + 1, power, two, asks, verdict };
}
