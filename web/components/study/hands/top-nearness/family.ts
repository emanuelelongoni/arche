// Families of subsets of a set with three points. A subset is a number from 0 to 7, with one bit for each point.

export const ALL = 7;
export const points = (s: number) => [0, 1, 2].filter((x) => s & (1 << x));
const sorted = (all: Iterable<number>) => [...new Set(all)].sort((a, b) => points(a).length - points(b).length || a - b);

/** All unions of members, the empty one included. */
export const unions = (family: number[]) => {
  const out = new Set([0]);
  for (const b of family) for (const u of [...out]) out.add(u | b);
  return sorted(out);
};
/** The members, their intersections two by two and three by three, and the whole. */
export const meets = (family: number[]) => {
  const out = new Set([ALL]);
  for (const s of family) for (const u of [...out]) out.add(u & s);
  return sorted(out);
};
export const generated = (family: number[]) => unions(meets(family));
export const isTopology = (family: number[]) => family.includes(0) && family.includes(ALL) && family.every((a) => family.every((b) => family.includes(a | b) && family.includes(a & b)));

export type Fault = { kind: "uncovered"; x: number } | { kind: "room"; x: number; a: number; b: number };
/** Why the unions of members are not the open sets of a topology: a point in no member, or a point without room in an intersection. */
export function fault(family: number[]): Fault | null {
  const x = [0, 1, 2].find((p) => !family.some((b) => b & (1 << p)));
  if (x !== undefined) return { kind: "uncovered", x };
  for (const a of family)
    for (const b of family)
      for (const p of points(a & b)) if (!family.some((c) => c & (1 << p) && (c & a & b) === c)) return { kind: "room", x: p, a, b };
  return null;
}
