// Families of subsets of a set with three elements, and the convex hull of points on a board.

import { upTo } from "../grp-foundations/groups.ts";

/** A subset is a number from 0 to 7: bit i says whether the element i belongs to it. */
export const within = (a: number, b: number) => (a & b) === a;
export const FULL = 7;
/** The smallest closed set around A, if there is one that lies in all others. */
export function closure(family: number[], a: number): number | undefined {
  const around = family.filter((c) => within(a, c));
  return around.find((c) => around.every((d) => within(c, d)));
}
/** The family with the whole set and all intersections. */
export function completed(family: number[]): number[] {
  const out = new Set([FULL, ...family]);
  for (const a of out) for (const b of out) out.add(a & b);
  return [...out].sort((a, b) => a - b);
}
/** What a closed set must contain as soon as it contains F: the pairs F, x with x in c(F), not in F and not yet in c(E) for a smaller part E of F. */
export function rules(family: number[]) {
  return upTo(8).flatMap((f) =>
    upTo(3)
      .filter((x) => closure(family, f)! & ~f & (1 << x) && !upTo(8).some((e) => e !== f && within(e, f) && closure(family, e)! & (1 << x)))
      .map((x) => ({ from: f, x })),
  );
}

export type Point = [number, number];
const turn = ([a, b]: Point, [c, d]: Point, [e, f]: Point) => (c - a) * (f - b) - (d - b) * (e - a);
/** The corners of the smallest convex set around some points, in order. */
export function hull(points: Point[]): Point[] {
  const all = [...points].sort((p, q) => p[0] - q[0] || p[1] - q[1]);
  if (all.length < 3) return all;
  const half = (o: Point[]) => {
    const out: Point[] = [];
    for (const p of o) {
      while (out.length > 1 && turn(out.at(-2)!, out.at(-1)!, p) <= 0) out.pop();
      out.push(p);
    }
    return out.slice(0, -1);
  };
  return [...half(all), ...half([...all].reverse())];
}
/** Does a point lie in the convex set with these corners, its edge included? */
export function covers(corners: Point[], p: Point): boolean {
  if (corners.length < 2) return corners.some((c) => c[0] === p[0] && c[1] === p[1]);
  if (corners.length === 2) {
    const [a, b] = corners;
    return turn(a, b, p) === 0 && (p[0] - a[0]) * (p[0] - b[0]) + (p[1] - a[1]) * (p[1] - b[1]) <= 0;
  }
  return corners.every((c, i) => turn(c, corners[(i + 1) % corners.length], p) >= 0);
}

/** A shortest chain from x to y in the residues modulo n, in steps by ±a (0) or ±b (1). */
export function chain(n: number, a: number, b: number, x: number, y: number): { to: number; by: number }[] | null {
  const from = new Map<number, { before: number; by: number }>([[x, { before: -1, by: -1 }]]);
  const queue = [x];
  for (const u of queue) for (const [by, s] of [[0, a], [0, n - (a % n)], [1, b], [1, n - (b % n)]]) {
    const v = (u + s) % n;
    if (!from.has(v)) {
      from.set(v, { before: u, by });
      queue.push(v);
    }
  }
  if (!from.has(y)) return null;
  const out: { to: number; by: number }[] = [];
  for (let v = y; v !== x; v = from.get(v)!.before) out.unshift({ to: v, by: from.get(v)!.by });
  return out;
}
