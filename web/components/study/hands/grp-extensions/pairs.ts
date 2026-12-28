// Pairs (a, x) with a modulo n and x = 0 for e, 1 for t. The square of (0, t) is (m, e), and t may turn the sign.

export interface Rule { n: number; sign: boolean; m: number }
export type Pair = [number, number];
const mod = (a: number, n: number) => ((a % n) + n) % n;
export const times = ({ n, sign, m }: Rule, [a, x]: Pair, [b, y]: Pair): Pair => [mod(a + (sign && x ? -b : b) + (x && y ? m : 0), n), (x + y) % 2];
export const pairs = (n: number): Pair[] => [0, 1].flatMap((x) => Array.from({ length: n }, (_, a) => [a, x] as Pair));
/** The equation of the errors holds. */
export const holds = ({ n, sign, m }: Rule) => !sign || (2 * m) % n === 0;
/** How often each order occurs, for a group. */
export function orders(r: Rule): Map<number, number> {
  const out = new Map<number, number>();
  for (const g of pairs(r.n)) {
    let [k, x] = [1, g];
    while (x[0] || x[1]) [k, x] = [k + 1, times(r, x, g)];
    out.set(k, (out.get(k) ?? 0) + 1);
  }
  return new Map([...out].sort((a, b) => a[0] - b[0]));
}
export function named(r: Rule): string {
  const { n, sign, m } = r;
  if (orders(r).has(2 * n)) return `the cyclic group with ${2 * n} elements`;
  if (!sign || n < 3) return `the pairs with addition in both places, with ${2 * n} elements`;
  if (!m) return `the symmetries of a regular polygon with ${n} corners`;
  return n === 4 ? "the quaternion group" : `a group with ${2 * n} elements in which every (a, t) has order four`;
}
