// Strings of beads whose colours are elements of a small abelian group, and how they fall into minimal white parts.

export type Colours = { name: string; add: (a: number, b: number) => number; names: string[] };
const cyclic = (n: number, name: string): Colours => ({ name, add: (a, b) => (a + b) % n, names: ["white", "c", "c²", "c³", "c⁴"].slice(0, n) });
export const COLOURS: Colours[] = [cyclic(2, "two colours"), cyclic(3, "three"), cyclic(4, "four, as for √−14"), { name: "four, each with the square white", add: (a, b) => a ^ b, names: ["white", "a", "b", "ab"] }];

/** How many beads of each colour. */
export type String_ = number[];
export const total = (g: Colours, s: String_) => s.reduce((t, n, k) => Array.from({ length: n }).reduce<number>((u) => g.add(u, k), t), 0);
const below = (s: String_): String_[] => s.reduce<String_[]>((all, n) => all.flatMap((t) => Array.from({ length: n + 1 }, (_, k) => [...t, k])), [[]]);
const size = (s: String_) => s.reduce((a, b) => a + b, 0);
/** White, not empty, and no proper part of it is white except the empty one. */
export const minimal = (g: Colours, s: String_) => size(s) > 0 && total(g, s) === 0 && below(s).every((t) => size(t) === 0 || size(t) === size(s) || total(g, t) !== 0);

/** One division of the string into the fewest and one into the most minimal white parts, or null if the string is not white. */
export function divide(g: Colours, s: String_) {
  if (total(g, s)) return null;
  const parts = below(s).filter((t) => minimal(g, t));
  const known = new Map<string, { few: String_[]; many: String_[] }>();
  const go = (rest: String_): { few: String_[]; many: String_[] } => {
    const first = rest.findIndex(Boolean);
    if (first < 0) return { few: [], many: [] };
    const old = known.get(rest.join());
    if (old) return old;
    let [few, many]: (String_[] | null)[] = [null, null];
    for (const t of parts) {
      if (!t[first] || t.some((n, k) => n > rest[k])) continue;
      const next = go(rest.map((n, k) => n - t[k]));
      if (!few || next.few.length + 1 < few.length) few = [t, ...next.few];
      if (!many || next.many.length + 1 > many.length) many = [t, ...next.many];
    }
    const found = { few: few!, many: many! };
    known.set(rest.join(), found);
    return found;
  };
  return go(s);
}
