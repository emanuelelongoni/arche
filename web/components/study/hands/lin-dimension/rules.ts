// Rules (x, y) → (ax + by, cx + dy) on pairs of whole numbers: what is missed, and which trail a point lies on.
import { gcd } from "../numbers.ts";

export type Rule = { a: number; b: number; c: number; d: number };
export type Pair = [number, number];
export const send = ({ a, b, c, d }: Rule, [x, y]: Pair): Pair => [a * x + b * y, c * x + d * y];
export const det = ({ a, b, c, d }: Rule) => a * d - b * c;
export const same = (p: Pair, q: Pair) => p[0] === q[0] && p[1] === q[1];
const no0 = (v: number) => (v === 0 ? 0 : v); // no −0
/** The pair that goes to y, as numerators over the determinant. Only for a determinant other than 0. */
export const over = ({ a, b, c, d }: Rule, [x, y]: Pair): Pair => [no0(d * x - b * y), no0(a * y - c * x)];
/** The pair of whole numbers that goes to y, or null. Only for a determinant other than 0. */
export function before(r: Rule, y: Pair): Pair | null {
  const [[p, q], n] = [over(r, y), det(r)];
  return p % n || q % n ? null : [no0(p / n), no0(q / n)];
}

/** How many steps can lead to y: 0 if it is missed, Infinity if one can go back for ever. */
export function steps(r: Rule, y: Pair): number {
  return det(r) ? origin(r, y).steps : stepsFlat(r, y);
}
/**
 * For a determinant other than 0: go back from y as far as possible. Either one ends at a missed point,
 * or one can go back for ever. The second happens if the determinant is 1 or −1, and else exactly if y returns to itself after one or two steps.
 */
export function origin(r: Rule, y: Pair): { steps: number; start: Pair | null } {
  if (Math.abs(det(r)) === 1 || same(send(r, send(r, y)), y)) return { steps: Infinity, start: null };
  let n = 0;
  for (let z = before(r, y); z; z = before(r, y)) [y, n] = [z, n + 1];
  return { steps: n, start: y };
}
/** For the determinant 0 the rule goes to the multiples of one pair p, and there it multiplies by a + d. */
function stepsFlat(r: Rule, y: Pair): number {
  const g = gcd(gcd(r.a, r.b), gcd(r.c, r.d));
  if (same(y, [0, 0])) return Infinity;
  if (!g) return 0;
  const [p, q] = r.a || r.c ? [r.a, r.c] : [r.b, r.d];
  const u = gcd(p, q);
  const at: Pair = [(p / u) * g, (q / u) * g]; // generates what is reached in one step
  if (y[0] * at[1] !== y[1] * at[0]) return 0;
  let k = at[0] ? y[0] / at[0] : y[1] / at[1];
  if (!Number.isInteger(k)) return 0;
  const t = Math.abs(r.a + r.d);
  if (t === 1) return Infinity;
  let n = 1;
  while (t && k % t === 0) [k, n] = [k / t, n + 1];
  return n;
}
/** For the determinant 0: a pair other than (0, 0) that goes to (0, 0). */
export function lost({ a, b, c, d }: Rule): Pair {
  const [p, q] = a || b ? [-b, a] : c || d ? [-d, c] : [1, 0];
  const g = gcd(p, q);
  return [no0(p / g), no0(q / g)];
}
/** For the determinant 0: does the trail of y come back to a point where it has been? */
export const returns = (r: Rule, y: Pair) => Math.abs(r.a + r.d) < 2 || same(send(r, y), [0, 0]);
export const trail = (r: Rule, y: Pair, n: number) => {
  const all = [y];
  while (all.length < n) all.push(send(r, all[all.length - 1]));
  return all;
};
/** The part of the segment from p to q with |x| ≤ w and |y| ≤ h, as a list of one, or null. A trail may leave the drawing and come back. */
export function visible(p: Pair, q: Pair, w: number, h: number): [[Pair, Pair]] | null {
  let [lo, hi] = [0, 1];
  for (const [k, m] of [[0, w], [1, h]]) {
    const v = q[k] - p[k];
    if (!v && Math.abs(p[k]) > m) return null;
    if (v) [lo, hi] = [Math.max(lo, (-Math.sign(v) * m - p[k]) / v), Math.min(hi, (Math.sign(v) * m - p[k]) / v)];
  }
  const on = (t: number): Pair => [p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])];
  return lo < hi ? [[on(lo), on(hi)]] : null;
}
