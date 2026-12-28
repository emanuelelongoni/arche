// An action of a small group, put together from its transitive pieces.

export interface Kind {
  /** What leaves a point of the piece in its place. */
  stays: string;
  points: number;
  /** How many of its points each of the elements in `tests` leaves in their places. */
  fixed: number[];
}
export interface Builder {
  name: string;
  tests: string[];
  kinds: Kind[];
  /** Two collections of pieces with the same numbers of fixed points: take these away, and put those in. */
  swap: [number[], number[]];
}
export const BUILDERS: Builder[] = [
  {
    name: "S₃",
    tests: ["e", "a transposition", "a three-cycle"],
    kinds: [
      { stays: "S₃", points: 1, fixed: [1, 1, 1] },
      { stays: "A₃", points: 2, fixed: [2, 0, 2] },
      { stays: "of order 2", points: 3, fixed: [3, 1, 0] },
      { stays: "{e}", points: 6, fixed: [6, 0, 0] },
    ],
    swap: [[2, 0, 0, 1], [0, 1, 2, 0]],
  },
  {
    name: "V₄",
    tests: ["e", "a", "b", "c"],
    kinds: [
      { stays: "V₄", points: 1, fixed: [1, 1, 1, 1] },
      { stays: "{e, a}", points: 2, fixed: [2, 2, 0, 0] },
      { stays: "{e, b}", points: 2, fixed: [2, 0, 2, 0] },
      { stays: "{e, c}", points: 2, fixed: [2, 0, 0, 2] },
      { stays: "{e}", points: 4, fixed: [4, 0, 0, 0] },
    ],
    swap: [[0, 1, 1, 1, 0], [2, 0, 0, 0, 1]],
  },
];
export const total = (b: Builder, n: number[]) => b.kinds.reduce((s, k, i) => s + k.points * n[i], 0);
export const fixedBy = (b: Builder, n: number[]) => b.tests.map((_, t) => b.kinds.reduce((s, k, i) => s + k.fixed[t] * n[i], 0));
/** The other actions in which each element leaves as many points in place. */
export function twins(b: Builder, n: number[]): number[][] {
  const [out, back] = b.swap;
  const go = (from: number[], less: number[], more: number[]): number[][] => {
    const next = from.map((x, i) => x - less[i] + more[i]);
    return from.some((x, i) => x < less[i]) ? [] : [next, ...go(next, less, more)];
  };
  return [...go(n, out, back), ...go(n, back, out)];
}
/** In how many ways m points can be put together from the pieces. */
export function howMany(b: Builder, m: number, from = 0): number {
  if (from === b.kinds.length) return m === 0 ? 1 : 0;
  let s = 0;
  for (let left = m; left >= 0; left -= b.kinds[from].points) s += howMany(b, left, from + 1);
  return s;
}
