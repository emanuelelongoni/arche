// Sets of real numbers made of the whole numbers 0 to 5, the intervals between them and the two rays outside.

/** An interval without its ends: nothing of it, all of it, its fractions, or its other numbers. */
export type Fill = "none" | "all" | "frac" | "rest";
/** `gaps[i]` lies to the left of the point i, and the last one to the right of the last point. */
export interface Pieces {
  gaps: Fill[];
  points: boolean[];
}
export const POINTS = 6;
const OTHER: Record<Fill, Fill> = { none: "all", all: "none", frac: "rest", rest: "frac" };

export const swap = (a: Pieces): Pieces => ({ gaps: a.gaps.map((g) => OTHER[g]), points: a.points.map((p) => !p) });
/** All numbers that touch the set. Each interval holds fractions and other numbers everywhere, so either kind touches the whole of it and both ends. */
export const closure = (a: Pieces): Pieces => ({
  gaps: a.gaps.map((g) => (g === "none" ? "none" : "all")),
  points: a.points.map((p, i) => p || a.gaps[i] !== "none" || a.gaps[i + 1] !== "none"),
});
export const interior = (a: Pieces) => swap(closure(swap(a)));
/** What the closure has and the interior has not. */
export const boundary = (a: Pieces): Pieces => {
  const [k, i] = [closure(a), interior(a)];
  return { gaps: k.gaps.map((g, n) => (g === i.gaps[n] ? "none" : "all")), points: k.points.map((p, n) => p && !i.points[n]) };
};
export const name = (a: Pieces) => a.gaps.join() + a.points.join();
export const same = (a: Pieces, b: Pieces) => name(a) === name(b);
export const nothing = (a: Pieces) => a.gaps.every((g) => g === "none") && !a.points.some(Boolean);

/** All sets that closure and complement make, in any order. */
export function orbit(a: Pieces) {
  const found = [a];
  for (const s of found) for (const t of [closure(s), swap(s)]) if (!found.some((u) => same(u, t))) found.push(t);
  return found;
}
