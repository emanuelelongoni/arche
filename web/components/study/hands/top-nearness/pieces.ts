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
/** All numbers with an open interval around them that misses the set. */
export const outside = (a: Pieces) => swap(closure(a));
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

/** The seven rows of moves that cannot be shortened and do not end with a swap, read from right to left: `o` is the outside, `s` the swap. */
export const WORDS = ["", "o", "oo", "ooo", "os", "oos", "ooos"];
export const play = (word: string, a: Pieces) => [...word].reduceRight((b, m) => (m === "o" ? outside(b) : swap(b)), a);

const list = (all: string[]) => (all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
/** In words, the numbers that are in `b` and not in `a`. Nothing, if there are none. */
export function more(a: Pieces, b: Pieces) {
  const points = b.points.flatMap((p, i) => (p && !a.points[i] ? [String(i)] : []));
  const where = (i: number) => (i === 0 ? "below 0" : i === POINTS ? `above ${POINTS - 1}` : `between ${i - 1} and ${i}`);
  const gaps = b.gaps.flatMap((g, i) => {
    const old = a.gaps[i];
    if (g === "none" || g === old || old === "all") return [];
    const kind: Fill = g === "all" ? OTHER[old] : g;
    return [`${{ all: "the numbers", frac: "the fractions", rest: "the numbers that are not fractions", none: "" }[kind]} ${where(i)}`];
  });
  return list([...points, ...gaps]);
}
