// The tests for the right side of a system of three equations.
import { QQ, kernel, q, rank, solve, type Q } from "../lin-shared/exact.ts";

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** A vector of fractions as the shortest whole vector on its line, whose first entry other than 0 is positive. */
export function whole(v: Q[]): number[] {
  const d = v.reduce((l, x) => (l * x[1]) / gcd(l, x[1]), 1);
  const n = v.map((x) => (x[0] * d) / x[1]);
  const g = n.reduce(gcd, 0) || 1;
  const s = (n.find(Boolean) ?? 1) < 0 ? -1 : 1;
  return n.map((x) => (s * x) / g || 0);
}
const up = (A: number[][]) => A.map((r) => r.map((x) => q(x)));
/** The rank of A, independent tests for the right sides, independent solutions for the right side 0, and one solution for b. */
export function system(A: number[][], b: number[]) {
  const M = up(A);
  const T = A[0].map((_, j) => M.map((r) => r[j]));
  return { rank: rank(QQ, M), tests: kernel(QQ, T).map(whole), zero: kernel(QQ, M).map(whole), x: solve(QQ, M, b.map((x) => q(x))).x };
}
