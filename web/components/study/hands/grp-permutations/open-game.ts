/** Three people, three boxes, two openings each. Everything is numbered from 1. */

/** What one person does: the first box, and the second one after each slip that is not the own one. */
export type Person = { first: number; then: Record<number, number> };
export type Plan = Person[];

const ALL = [1, 2, 3];
export const OPENINGS = 2;
export const others = (p: number) => ALL.filter((q) => q !== p);

/** The six arrangements: `s[b - 1]` is the slip in box b. */
export const ARRANGEMENTS: number[][] = ALL.flatMap((a) => others(a).map((b) => [a, b, 6 - a - b]));

const person = (first: number, x: number, bx: number, y: number, by: number): Person => ({ first, then: { [x]: bx, [y]: by } });
export const GIVEN: { name: string; plan: Plan }[] = [
  { name: "all from the left", plan: [person(1, 2, 2, 3, 2), person(1, 1, 2, 3, 2), person(1, 1, 2, 2, 2)] },
  { name: "own box, then the next", plan: [person(1, 2, 2, 3, 2), person(2, 1, 3, 3, 3), person(3, 1, 1, 2, 1)] },
  { name: "follow the slips", plan: [person(1, 2, 2, 3, 3), person(2, 1, 1, 3, 3), person(3, 1, 1, 2, 2)] },
];

/** The boxes that the plan names to person p, until the own slip is seen. */
export function walk(plan: Plan, p: number, s: number[]): number[] {
  const { first, then } = plan[p - 1];
  return s[first - 1] === p ? [first] : [first, then[s[first - 1]]];
}

/** Those who do not find their slip if every box is closed again. */
export const losers = (plan: Plan, s: number[]) => ALL.filter((p) => !walk(plan, p, s).some((b) => s[b - 1] === p));

/** The game in which boxes stay open: the slips in the order in which they become visible, one list for each turn. */
export function turns(plan: Plan, s: number[]): number[][] {
  const open: number[] = [];
  const seen = () => open.map((b) => s[b - 1]);
  const rows: number[][] = [];
  for (const p of ALL) {
    if (seen().includes(p)) continue;
    const before = open.length;
    for (const b of [...walk(plan, p, s), ...ALL]) if (!seen().includes(p) && !open.includes(b)) open.push(b);
    rows.push(seen().slice(before));
  }
  return rows;
}

export const short = (rows: number[][]) => rows.every((t) => t.length <= OPENINGS);

/** The same plan with one more step at one place: the first box, or the box after a slip. */
export function changed(plan: Plan, p: number, slip: number | null, box: number): Plan {
  return plan.map((x, i) => {
    if (i !== p - 1) return x;
    if (slip !== null) return { ...x, then: { ...x.then, [slip]: box } };
    // The second box must differ from the first one.
    const then = Object.fromEntries(Object.entries(x.then).map(([q, b]) => [q, b === box ? x.first : b]));
    return { first: box, then };
  });
}
