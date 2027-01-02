// Formulas with each symbol before the things it is applied to.
export const PLACES: Record<string, number> = { "+": 2, "·": 2, "−": 1 };
export type Tree = { sign: string; of: Tree[] };

/** The number of open places at the beginning and after each symbol. */
export const open = (word: string[]) => word.reduce<number[]>((all, s) => [...all, all.at(-1)! - 1 + (PLACES[s] ?? 0)], [1]);
export function read(word: string[]): Tree {
  let i = 0;
  const next = (): Tree => {
    const sign = word[i++];
    return { sign, of: [...Array(PLACES[sign] ?? 0)].map(next) };
  };
  return next();
}
/** The value of a formula in an algebra: what a number gives, and what a symbol does with the values of its arguments. */
export type Algebra = { leaf: (n: number) => number; key: (sign: string, of: number[]) => number };
export const value = (t: Tree, a: Algebra): number => (t.of.length ? a.key(t.sign, t.of.map((s) => value(s, a))) : a.leaf(Number(t.sign)));
export const ALGEBRAS: { name: string; a: Algebra; rule: string }[] = [
  { name: "the number", a: { leaf: (n) => n, key: (s, [x, y]) => (s === "+" ? x + y : s === "·" ? x * y : -x) }, rule: "Each symbol calculates as usual." },
  { name: "the length", a: { leaf: () => 1, key: (_, of) => of.reduce((x, y) => x + y) + 1 }, rule: "A number counts 1, and each symbol adds up what it gets, and 1 more." },
  { name: "the levels", a: { leaf: () => 1, key: (_, of) => Math.max(...of) + 1 }, rule: "A number counts 1, and each symbol takes the larger of what it gets, and 1 more." },
  { name: "the ends", a: { leaf: () => 1, key: (_, of) => of.reduce((x, y) => x + y) }, rule: "A number counts 1, and each symbol only adds up what it gets." },
];
/** In the usual way of writing, with brackets where they are needed. */
export function usual(t: Tree, inside = 0): string {
  if (!t.of.length) return t.sign;
  const [x, y] = t.of;
  if (t.sign === "−") return `(−${usual(x, 2)})`;
  const s = t.sign === "+" ? `${usual(x)} + ${usual(y)}` : `${usual(x, 1)} · ${usual(y, 1)}`;
  return t.sign === "+" && inside ? `(${s})` : s;
}

// Words in the letters a, b, c.
export const LETTERS = ["a", "b", "c"];
export const times = (w: string) => LETTERS.map((l) => [...w].filter((x) => x === l).length);
/** At which of the three stages two words become equal: 0 as words, 1 if the order does not matter, 2 if repetitions do not matter either, 3 never. */
export function stage(u: string, v: string) {
  const [p, q] = [times(u), times(v)];
  return u === v ? 0 : p.join() === q.join() ? 1 : p.every((n, i) => !n === !q[i]) ? 2 : 3;
}
