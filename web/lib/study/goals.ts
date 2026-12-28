// Several goals at once. Their ways may have nothing in common, share a piece, or lie inside one another. Whatever they
// share is walked once and counts for all of them; what they do not share takes turns. It needs no page and no browser.
import type { NextData, Said } from "./next";
import { endingTo, EVERYTHING, legs, type Ending, type Entry, type Way } from "./way.ts";

/** All goals, the first one first. Whoever wants everything and something else besides wants that something. */
export const goalsOf = (s: Pick<Said, "goal" | "also">): string[] => {
  const all = [...new Set([s.goal, ...(s.also ?? [])])].filter((g) => g !== null);
  return all.length > 1 ? all.filter((g) => g !== EVERYTHING) : all;
};

/** The way of one goal beside the others. */
export interface Lane {
  goal: string;
  /** Goals that lie on this way. They are reached first, and cost nothing. */
  within: string[];
  /** Its readings by their places, in the order in which it is walked. */
  read: number[];
  way: Set<number>;
  /** The entries behind them, if the goal is one that no reading shows. */
  end: Ending | null;
}
/** A step: a reading by its place, or an entry of the library. */
export type Step = { of: number; entry?: undefined } | { entry: Entry; of?: undefined };
/** What was done, in order of time: places of readings, and names of entries. */
export type Past = (number | string)[];

/** The ways of some goals, none of which lies inside another. A goal whose way is not known is left out. */
export function lanesOf(d: NextData, goals: string[], way: Way): Lane[] {
  const all = goals.flatMap((goal): Lane[] => {
    const end = endingTo(d, goal);
    const read = [...new Set(legs(d, goal, way).flatMap((l) => l.read))];
    return read.length || end ? [{ goal, within: [], read, way: new Set(read), end }] : [];
  });
  const holds = (a: Lane, b: Lane) => b.read.every((i) => a.way.has(i)) && (b.end?.last ?? []).every((e) => a.end?.last.some((x) => x.id === e.id));
  // Of two goals with the same way the first one keeps it.
  const over = (a: Lane, b: Lane) => a !== b && holds(a, b) && (!holds(b, a) || all.indexOf(a) < all.indexOf(b));
  return all
    .filter((b) => !all.some((a) => over(a, b)))
    .map((a) => {
      const inner = all.filter((b) => over(a, b)).sort((x, y) => x.read.length - y.read.length);
      return { ...a, within: inner.map((b) => b.goal), read: [...new Set([...inner, a].flatMap((l) => l.read))] };
    });
}

/** So many readings of one inquiry in a row, if there are as many, before another goal has its turn. One more if that ends it. */
export const RUN = 3;
/** After so many steps for a goal that also served others comes one that is only its own, if there is one. */
export const SHARED = 3;

export interface Turn {
  step: Step;
  lane: Lane;
}
/**
 * The next step. An inquiry that was begun goes on for a few readings. Then the goal has its turn that waited longest;
 * a step that serves several goals counts for each of them. In its turn a goal takes first what others need too, but
 * after some of that also something of its own, so that nobody has to wait for weeks for what they chose.
 */
export function turn(d: NextData, lanes: Lane[], has: (i: number) => boolean, off: (id: string) => boolean, met: (id: string) => boolean, past: Past, oneByOne = false): Turn | null {
  const lacks = (i: number) => !has(i) && !off(d.readings[i].id);
  const heads = lanes.flatMap((lane) => {
    const of = lane.read.find(lacks);
    if (of !== undefined) return [{ lane, step: { of } as Step }];
    const entry = lane.end?.last.find((e) => !met(e.id) && !off(e.id));
    return entry ? [{ lane, step: { entry } as Step }] : [];
  });
  if (heads.length < 2 || oneByOne) return heads[0] ?? null;
  const open = heads.map((h) => h.lane);
  const serves = (lane: Lane, x: number | string) => (typeof x === "number" ? lane.way.has(x) : !!lane.end?.last.some((e) => e.id === x));
  const many = (x: number | string) => open.filter((l) => serves(l, x)).length;
  const ready = (i: number) => lacks(i) && d.readings[i].needs.every((j) => !lacks(j));

  const last = past.at(-1);
  if (last !== undefined) {
    const kind = (x: number | string) => (typeof x === "number" ? d.readings[x].inquiry : "");
    const run = past.length - 1 - past.findLastIndex((x) => kind(x) !== kind(last));
    for (const { lane, step } of heads) {
      if (!serves(lane, last)) continue;
      if (typeof last === "string") {
        if (step.entry && run < RUN) return { lane, step };
        continue;
      }
      const more = lane.read.filter((i) => lacks(i) && d.readings[i].inquiry === kind(last));
      const of = more.find(ready);
      if (of !== undefined && (run < RUN || (run === RUN && more.length === 1))) return { lane, step: { of } };
    }
  }
  const waits = open.map((l) => past.length - 1 - past.findLastIndex((x) => serves(l, x)));
  const never = open.map((l) => !past.some((x) => serves(l, x)));
  let best = 0;
  const weight = (k: number) => (never[k] ? 1e6 : waits[k]) + (heads[k].step.of === undefined ? 0 : many(heads[k].step.of!) / 100);
  open.forEach((_, k) => weight(k) > weight(best) && (best = k));
  const { lane, step } = heads[best];
  if (step.entry) return { lane, step };
  const mine = past.filter((x) => serves(lane, x)).slice(-SHARED);
  const full = mine.length === SHARED && mine.every((x) => many(x) > 1);
  const shared = lane.read.find((i) => ready(i) && many(i) > 1);
  const own = lane.read.find((i) => ready(i) && many(i) === 1);
  const of = (full ? (own ?? shared) : (shared ?? own)) ?? step.of;
  return { lane, step: { of } };
}

/** Adds a goal beside the others. One that rested goes on. */
export function addGoal(s: Said, goal: string) {
  const [first, ...more] = goal === EVERYTHING ? [goal] : [...new Set([...goalsOf(s), goal])].filter((g) => g !== EVERYTHING);
  s.goal = first;
  s.also = more;
  s.rest = (s.rest ?? []).filter((g) => g !== goal && (g === first || more.includes(g)));
}
/** Takes a goal away. What was done for it stays done. */
export function dropGoal(s: Said, goal: string) {
  const [first = null, ...more] = goalsOf(s).filter((g) => g !== goal);
  s.goal = first;
  s.also = more;
  s.rest = (s.rest ?? []).filter((g) => g !== goal);
}
