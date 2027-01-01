import { QQ, columns, kernel, q, solve, type Q } from "../lin-shared/exact.ts";

export type P2 = [number, number];
const table = (family: P2[]) => columns(family.map((v) => v.map((n) => q(n))), 2);
/** One name of v in the family, or null. */
export const nameOf = (family: P2[], v: P2): Q[] | null => (family.length ? (solve(QQ, table(family), v.map((n) => q(n))).x ?? null) : v.some(Boolean) ? null : []);
/** Names of 0 from which all others can be made. */
export const relations = (family: P2[]): Q[][] => (family.length ? kernel(QQ, table(family)) : []);
/** The places of those members that are combinations of the others. */
export const superfluous = (family: P2[]) => family.flatMap((v, k) => (nameOf(family.filter((_, i) => i !== k), v) ? [k] : []));
/** The same relation in whole numbers without a common factor, the first of them positive. */
export function inWholes(r: Q[]): number[] {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
  const all = r.reduce((l, [, d]) => (l * d) / gcd(l, d), 1);
  const n = r.map(([a, d]) => (a * all) / d);
  const g = n.reduce(gcd, 0) * Math.sign(n.find(Boolean)!);
  return n.map((x) => x / g || 0);
}
