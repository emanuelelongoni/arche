// Sets of pixels on an endless strip, and what lies around a pixel when one says which pixels it sees.

export interface Sight {
  name: string;
  /** What one adds to n to reach the pixels that n sees. */
  from: (n: number) => number[];
}
const even = (n: number) => n % 2 === 0;
export const SIGHTS: Sight[] = [
  { name: "itself and both neighbours", from: (n) => [n - 1, n, n + 1] },
  { name: "itself and the next on the right", from: (n) => [n, n + 1] },
  { name: "itself and its partner: 0 with 1, 2 with 3, …", from: (n) => (even(n) ? [n, n + 1] : [n - 1, n]) },
];

/** The pixels around which the set lies: those that see nothing outside it. Each pixel sees itself, so they belong to the set. */
export const core = (set: number[], sees: Sight["from"]) => set.filter((n) => sees(n).every((m) => set.includes(m)));
/** The pixels at which the fourth rule breaks for this set: it lies around them, but not around all that they see. */
export const broken = (set: number[], sees: Sight["from"]) => {
  const inner = core(set, sees);
  const safe = core(inner, sees);
  return inner.filter((n) => !safe.includes(n));
};
