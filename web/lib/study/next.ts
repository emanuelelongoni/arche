// What this browser knows about the reader for the page `/next`, and what follows from it. The answers are in the
// log of the drills (drilled.ts), so that everything a reader answers anywhere counts; here is only what they said.
import { begin } from "../diagnostics/probe.ts";
import { drilled, saidAt, toldKept, type Logged } from "./drilled.ts";
import { believe, DAY, FEWEST, proposals, restOf, still, type Answer, type Asking, type Belief, type Evidence, type Rest } from "./known.ts";
import { goalsOf, lanesOf, turn, type Lane, type Past, type Turn } from "./goals.ts";
import { justRead, larger, placeOf, type Place, type Step, type Work } from "./works.ts";
import { below, endingTo, EVERYTHING, HAVE, READ, wayOf, wayTo, type Ending, type Entry, type Stop, type Way } from "./way.ts";
import type { DrillView } from "../drill";
import type { Reader } from "./reader";

export interface NextReading {
  /** `inquiry/reading`, and the same with a point for an address. */
  id: string;
  slug: string;
  href: string;
  /** Otherwise it is only gathered: its statements stand together, and the way through them is still to be written. */
  written: boolean;
  /** Its question, as HTML and as text. */
  title: string;
  plain: string;
  inquiry: string;
  role: "spine" | "tangent" | "bridge";
  needs: number[];
  /** Why it needs each of them, as HTML; empty where nobody wrote it down. */
  because: string[];
  /** Readings that help with it although one can do without them, in whatever subject. */
  helps?: number[];
  /** What one can do after it, as HTML. */
  able?: string;
  /** The place of its subject. */
  tree: number;
  /** How many readings stand on it. */
  opens: number;
  /** How long it takes, roughly. */
  minutes: number;
  /** Whether it has a statement that can be asked for from memory. */
  recall: boolean;
  questions: { id: string; guess: number; needs: string[]; hard?: 1 | 2 | 3 }[];
  at: [number, number];
}
/** An idea that runs through several subjects, as somebody wrote it down in library/paths. All texts are HTML. */
export interface Idea {
  id: string;
  title: string;
  question: string;
  about: string;
  /** What it has to do with what the reader knows from elsewhere, by the names of `grounds`. */
  for: Record<string, string>;
  stations: Required<Stop>[];
}
/** A step from what the reader has: deeper into it, or into another subject. */
export interface Further {
  kind: "deepen" | "expand";
  /** An atom, or a reading as `inquiry/reading`. Under this name it is set aside or known, as a reading is. */
  id: string;
  href: string;
  /** Its question and what leads to it, as HTML. */
  title: string;
  why: string;
  from: number[];
  needs: string[];
  in?: string;
  idea?: string;
  /** An entry on the last stretch of the way to the aim. */
  last?: true;
}
export interface NextData {
  subjects: { id: string; title: string }[];
  readings: NextReading[];
  further: Further[];
  /** With its question, and an answer in short, as HTML. */
  inquiries: { id: string; title: string; question: string; answer: string }[];
  ideas: Idea[];
  /** What a reader may know from outside mathematics. */
  grounds: { id: string; title: string }[];
  /** The place of the reading to which a drill or a family of drills belongs. */
  owner: Record<string, number>;
  /** The same for everything asked by a page: a written reading, or a statement. */
  devs: Record<string, number>;
  background: { id: string; title: string }[];
  /** The ends of the ways to entries of the library, by their names: only of those that were asked for. */
  endings?: Record<string, Ending>;
  /** The larger texts: see works.ts. */
  works?: Work[];
  /** The journey made at `/way`: all its steps in the order shown there, readings by their places, and for which goals it was worked out. */
  journey?: { of: string; steps: (number | Step)[] };
}

/** What the belief about a reader needs, without what `/next` shows: for other pages, at `/next/known`. */
export interface Placing {
  readings: Pick<NextReading, "id" | "needs" | "tree" | "questions">[];
  subjects: NextData["subjects"];
  owner: Record<string, number>;
  devs: Record<string, number>;
}

/**
 * What a part of a stretch is to the others: a piece of the way to an aim; what one is mainly at, what goes on from
 * there, something close to it in another subject, and something far from it.
 */
export type Kind = "way" | "main" | "deeper" | "near" | "far";
/** The larger goal of some weeks, by the names of its inquiries and readings. It stays until it is reached or the reader wants something else. */
export interface Stretch {
  at: number;
  parts: { inquiry: string; kind: Kind; read: string[] }[];
}

export interface Said {
  v: 1;
  /** How far they say they have come, from 0 to 1; null before they were asked. Once it was asked about groups only. */
  from: number | null;
  /** The same for each subject, by its name. What is missing here was not said. */
  far: Record<string, number> | null;
  /** The subjects they want to study now; all, if there are none. */
  focus: string[];
  /** What the assessment is about: see `scopeOf`. */
  scope: string | null;
  /** What they say they do not know, of what a question may ask for. */
  lacks: string[];
  /** When the placement began and ended. */
  began: number | null;
  ended: number | null;
  /** What they corrected. */
  says: Record<string, { has: boolean; at: number }>;
  /** Set aside until then. */
  later: Record<string, number>;
  /** What they want to reach: see `stops` in way.ts. */
  goal: string | null;
  /** Which primary goal came from Find your way, if any. */
  journey?: string | null;
  /** Named places added from search outside the course catalogue, e.g. a particular proof. */
  places?: Record<string, { title: string; kind: string }>;
  /** Goals beside it that they study at the same time: see goals.ts. */
  also?: string[];
  /** Those of their goals that rest for now. */
  rest?: string[];
  /** Whether the goals come one after the other. Otherwise they take turns. */
  turns?: "one" | null;
  /** How they want to go there. */
  way: Way | null;
  /** What they know from outside mathematics. */
  grounds: string[];
  /** Subjects that they study from scratch, and since when: what they answered or said before does not count there. */
  fresh?: Record<string, number>;
  /** What the next weeks are for: see stretch.ts. */
  stretch?: Stretch | null;
  /** When each of the fields above was last changed, in milliseconds, so that two devices can be joined. */
  set: Partial<Record<Field, number>>;
}
type Field = Exclude<keyof Said, "v" | "set">;
const nothing = (): Said => ({ v: 1, from: null, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, journey: null, also: [], rest: [], turns: null, way: null, grounds: [], fresh: {}, stretch: null, set: {} });

export function said(r?: Reader | null): Said {
  try {
    const s = JSON.parse(localStorage.getItem(saidAt(r)) ?? "null") as Said | null;
    if (s?.v === 1) return { ...nothing(), ...s };
  } catch {
    // A private window, or something unreadable: begin anew.
  }
  return nothing();
}
export function say(change: (s: Said) => void): Said {
  const s = said();
  const before = said();
  change(s);
  for (const f of Object.keys(s) as (keyof Said)[]) if (f !== "v" && f !== "set" && JSON.stringify(s[f]) !== JSON.stringify(before[f])) s.set[f] = Date.now();
  const end = begin("progress");
  try {
    localStorage.setItem(saidAt(), JSON.stringify(s));
    end?.("ok");
    toldKept();
  } catch {
    end?.("failed");
    // Nothing can be kept here; the page works until it is closed.
  }
  return s;
}

/** The place of the reading that an answer speaks about, or -1. */
export function readingOf(d: Placing, drill: string): number {
  if (drill in d.owner) return d.owner[drill];
  const page = drill.includes("/") ? drill.slice(0, drill.indexOf("/")) : drill.replace(/\.check-\d+$/, "");
  return d.devs[page] ?? -1;
}

const ANSWER: Record<Logged["result"], Answer> = { right: "right", wrong: "wrong", helped: "unsure" };
/** An answer on the page that has just explained it says less. */
const ON_ITS_PAGE = 0.5;
/** Of the answers about one reading only the latest count: what was not known a month ago may be known now. */
const LATEST = 5;

/** The answers about each reading, in order of time. */
export function byReading(d: Placing, log: Logged[]): Logged[][] {
  const out: Logged[][] = d.readings.map(() => []);
  for (const l of log) out[readingOf(d, l.drill)]?.push(l);
  return out;
}
/** For each reading when to come back to it. What was answered well about the readings on it lets it rest longer. */
export function rests(d: Placing, log: Logged[]): (Rest | null)[] {
  const own = byReading(d, log);
  const above: number[][] = d.readings.map(() => []);
  d.readings.forEach((r, i) => {
    const good = own[i].filter((l) => l.result === "right").map((l) => l.at);
    if (good.length) r.needs.forEach((j) => above[j].push(...good));
  });
  return own.map((ls, i) => restOf(ls.map((l) => ({ answer: ANSWER[l.result], at: l.at })), above[i]));
}

/** Their own word about one reading counts as so many answers. With one, "I know this" changed nothing for somebody who had begun nothing. */
const WORD = 3;

export function evidence(d: Placing, log: Logged[], s: Said, now = Date.now()): Evidence[] {
  const out: Evidence[] = [];
  const answers = byReading(d, log);
  const rest = rests(d, log);
  d.readings.forEach((r, of) => {
    // Whoever begins from scratch has nothing there, whatever they answered before.
    const from = s.fresh?.[d.subjects[r.tree].id] ?? 0;
    const own = from ? answers[of].filter((l) => l.at >= from) : answers[of];
    // What was there may be forgotten, so an old answer says less than a new one, and the doubt comes back by itself.
    const there = rest[of] ? still(rest[of], now) : 1;
    // Answers on its own page are given after reading it.
    const read = own.find((l) => l.by !== "next")?.at ?? Infinity;
    const after = (at: number) => (at >= read ? { after: true } : {});
    const says = (s.says[r.id]?.at ?? 0) >= from ? s.says[r.id] : undefined;
    const latest = (ls: Logged[]) => [...new Map(ls.map((l) => [`${l.drill}#${l.case ?? ""}`, l])).values()].sort((a, b) => b.at - a.at).slice(0, LATEST);
    for (const l of [...latest(own.filter((l) => l.at < read)), ...latest(own.filter((l) => l.at >= read))]) {
      // What they say about themselves replaces the answers before it.
      if (says && l.at < says.at) continue;
      const q = r.questions.find((x) => x.id === l.drill);
      out.push({ of, answer: ANSWER[l.result], guess: q?.guess ?? 0.25, hard: q?.hard, weight: (l.by === "next" ? 1 : ON_ITS_PAGE) * there, ...after(l.at) });
    }
    if (says) out.push({ of, answer: says.has ? "right" : "unsure", guess: 0.12, weight: WORD, ...after(says.at) });
  });
  return out;
}

/**
 * How far they said they have come in each subject. The form shows "Nothing yet" until one changes it, so a subject left as
 * it was is one in which nothing was begun.
 */
export const farOf = (d: Placing, s: Said) => d.subjects.map(({ id }) => (s.fresh?.[id] ? 0 : null) ?? s.far?.[id] ?? (id === "groups" ? s.from : null) ?? (s.far ? 0 : null));
/** Whether they were asked anything yet. */
export const asked = (s: Said) => s.far !== null || s.from !== null;
export const beliefOf = (d: Placing, log: Logged[], s: Said, now = Date.now(), many?: number): Belief => believe(d.readings, farOf(d, s), evidence(d, log, s, now), many);

/** What an assessment is about, and how long it may be. */
export interface Scope extends Asking {
  among: boolean[];
  /** The subjects it speaks of, by their places. */
  trees: number[];
  first?: boolean[];
}
/**
 * An assessment by its name.
 *
 * - `all`: every subject in which the reader says they have come somewhere, or that they want to study.
 * - `tree:<subject>`: that subject, and what it needs of others.
 * - `before:<subject>`: for somebody who has not begun there, only what its first readings need, and whether they are new. A few questions before one begins.
 * - `inquiry:<id>`: an inquiry with all it stands on.
 * - `goal:<aim>`: the same for any aim.
 * - `goals`: the same for all goals that do not rest. What several of them need is asked once.
 * - `stretch`: the readings of the last weeks' goal, when it is reached.
 * - `check:<subject>`: what the reader once had there, and the readings next to it. A few questions, when the doubt has grown.
 */
export function scopeOf(d: NextData, name: string, s: Said, log: Logged[]): Scope {
  const [kind, id] = name.split(":");
  const tree = d.subjects.findIndex((t) => t.id === id);
  const all = d.readings.map((_, i) => i);
  const of = (l: Iterable<number>, fewest: number, most: number): Scope => {
    const set = new Set(l);
    return { among: all.map((i) => set.has(i)), trees: [...new Set([...set].map((i) => d.readings[i].tree))], fewest, most };
  };
  const inTree = all.filter((i) => d.readings[i].tree === tree);
  const come = (k: number) => farOf(d, s)[k] ?? 0;
  const begin = (trees: number[]) => (trees.length ? { first: d.readings.map((r) => trees.includes(r.tree)) } : {});
  if (kind === "tree") return { ...of(below(d, inTree), 5, 12), ...begin(come(tree) ? [tree] : []) };
  if (kind === "before") {
    const first = inTree.filter((i) => d.readings[i].needs.every((j) => d.readings[j].tree !== tree));
    return of(below(d, first), 2, 6);
  }
  if (kind === "inquiry") return of(below(d, all.filter((i) => d.readings[i].inquiry === id)), 3, 10);
  if (kind === "stretch" && s.stretch) return of(partsOf(d, s.stretch).flatMap((p) => p.read), 4, 8);
  if (kind === "goal" && id !== EVERYTHING) {
    const way = wayTo(d, name.slice(5));
    // No reading leads to some entries. Then the questions are about what the reader says they have.
    if (way.size) return of(way, 3, 12);
  }
  const goals = kind === "goals" ? wayAll(d, s) : null;
  if (goals?.size) return of(goals, 3, Math.min(20, 8 + 4 * active(s).length));
  if (kind === "check") {
    const own = byReading(d, log);
    const had = inTree.filter((i) => own[i].length || s.says[d.readings[i].id]);
    return of([...had, ...inTree.filter((i) => d.readings[i].needs.some((j) => had.includes(j)))], 2, 6);
  }
  const some = d.subjects.flatMap(({ id }, k) => ((farOf(d, s)[k] ?? 0) > 0 || s.focus.includes(id) ? [k] : []));
  // The first question comes from a subject in which they have come somewhere: one they want to study, or else where they are farthest.
  const rank = (k: number) => (come(k) ? come(k) + (s.focus.includes(d.subjects[k].id) ? 1 : 0) : 0);
  const best = Math.max(0, ...some.map(rank));
  return {
    ...of(some.length ? below(d, all.filter((i) => some.includes(d.readings[i].tree))) : all, 6, Math.min(24, 8 + 4 * Math.max(1, some.length))),
    ...begin(best ? some.filter((k) => rank(k) === best) : []),
  };
}

/** Whether a reading counts as had on the reader's way. */
export function walked(d: Placing, b: Belief, log: Logged[], way: Way): (i: number) => boolean {
  const read = new Set(log.filter((l) => l.by !== "next").map((l) => readingOf(d, l.drill)));
  return (i) => b.held[i] >= (read.has(i) ? READ : HAVE[way]);
}
/** The goals that do not rest, in the reader's order. Everything has no way of its own and is not among them. */
export const active = (s: Said) => goalsOf(s).filter((g) => g !== EVERYTHING && !s.rest?.includes(g));
/** Whether every goal rests: then nothing new is proposed, and only what was read comes back. */
export const paused = (s: Said) => goalsOf(s).length > 0 && goalsOf(s).every((g) => s.rest?.includes(g));
/** What the order of a journey depends on. */
export const plannedBy = (s: Said) => JSON.stringify([s.goal, s.also ?? [], s.rest ?? [], s.turns ?? null]);
/**
 * What is left of the journey made at `/way`, in its order, without what was put off. Null if there is none: then the goals
 * take turns as in goals.ts. A reader sees both pages, so only one of them may decide what comes next.
 */
export function left(d: NextData, b: Belief, log: Logged[], s: Said, now: number): (number | Step)[] | null {
  if (!s.goal || s.journey !== s.goal || d.journey?.of !== plannedBy(s)) return null;
  const has = walked(d, b, log, wayOf(s.way));
  return d.journey.steps.filter((x) => {
    const r = typeof x === "number" ? d.readings[x] : x;
    const told = s.says[r.id];
    const fresh = typeof x === "number" ? (s.fresh?.[d.subjects[d.readings[x].tree].id] ?? 0) : 0;
    return !(told && told.at >= fresh ? told.has : typeof x === "number" && has(x)) && !((s.later[r.id] ?? 0) > now);
  });
}
const isReading = (x: number | Step): x is number => typeof x === "number";
/** The readings on the ways to all these goals; null, if there is none. */
const wayAll = (d: NextData, s: Said) => (active(s).length ? new Set(active(s).flatMap((g) => [...wayTo(d, g)])) : null);
/** So many of the last steps say whose turn it is. */
const STEPS = 60;
/**
 * What was done, in order. An answer on its own page shows that a reading was read. Of an entry, and of a reading that
 * asks nothing, only the reader can say so.
 */
export function pastOf(d: NextData, log: Logged[], s: Said): Past {
  return [...readAt(d, log, s), ...Object.entries(s.says).flatMap(([id, x]): [string, number][] => (x.has && !/[/:]/.test(id) && !d.readings.some((r) => r.id === id) ? [[id, x.at]] : []))].sort((x, y) => x[1] - y[1]).slice(-STEPS).map(([x]) => x);
}
/** When each reading was last read, as far as it shows. */
export function readAt(d: NextData, log: Logged[], s: Said): [number, number][] {
  const at = new Map<number, number>();
  for (const l of log) if (l.by !== "next" && readingOf(d, l.drill) >= 0) at.set(readingOf(d, l.drill), l.at);
  d.readings.forEach((r, i) => !r.questions.length && s.says[r.id]?.has && at.set(i, s.says[r.id].at));
  return [...at];
}
/** The next step to the goals, and whose turn it is. With one goal its way is walked in its own order. */
export function turnOf(d: NextData, b: Belief, log: Logged[], s: Said, now: number, lanes = lanesOf(d, active(s), wayOf(s.way))): Turn | null {
  return turn(d, lanes, walked(d, b, log, wayOf(s.way)), (id) => (s.later[id] ?? 0) > now, (id) => metEntry(s, { id }), pastOf(d, log, s), s.turns === "one");
}
/**
 * The next reading on the way to the goals: one that the reader does not seem to have and did not put off. What stands
 * before it was read, had or put off. Null if it is the turn of an entry, or if nothing is left.
 */
export const onWay = (d: NextData, b: Belief, log: Logged[], s: Said, now: number): number | null => {
  const way = left(d, b, log, s, now);
  return way ? (way.find(isReading) ?? null) : (turnOf(d, b, log, s, now)?.step.of ?? null);
};

/** Whether an entry on the last stretch was read: only the reader can say so. */
export const metEntry = (s: Said, e: Pick<Entry, "id">) => !!s.says[e.id]?.has;
/** The next entry on the way to a goal, if it is not a journey, once the readings before it are read, had or put off, and it is its turn. */
export const onLast = (d: NextData, b: Belief, log: Logged[], s: Said, now: number): Entry | null =>
  left(d, b, log, s, now) ? null : (turnOf(d, b, log, s, now)?.step.entry ?? null);
/** What an entry gives to the way, as HTML. */
export function whyEntry(end: Ending, e: Entry): string {
  const k = end.last.indexOf(e);
  if (k === end.last.length - 1) return "This is where you wanted to come.";
  const by = end.last.find((x) => x.needs.some((n) => n.to === k));
  const why = by?.needs.find((n) => n.to === k)!.why;
  return by ? `For “${by.title}” you need this${why ? `: ${why}` : "."}` : "";
}

/** The parts of a stretch with the places of their readings. What the library has no more is left out. */
export function partsOf(d: Pick<NextData, "readings">, x: Stretch): { inquiry: string; kind: Kind; read: number[] }[] {
  const at = new Map(d.readings.map((r, i) => [r.id, i]));
  return x.parts.map((p) => ({ ...p, read: p.read.flatMap((id) => at.get(id) ?? []) })).filter((p) => p.read.length);
}
/** Whether the stretch still belongs to what the reader wants. */
export const holds = (s: Said): s is Said & { stretch: Stretch } => !!s.stretch && (["goal", "also", "rest", "turns", "way", "focus", "far", "fresh"] as const).every((f) => (s.set[f] ?? 0) <= s.stretch!.at);
/** What one is mainly at comes a little oftener than the rest. */
const MAINLY = 1.3;
/** So probable must all be that a reading needs before it comes. */
const STANDS = 0.7;
/**
 * The next reading of the stretch, or null when all of it was read, had or put off. The way to an aim is walked in its order.
 * Several goals take turns in it as they do outside. Otherwise the part comes next of which the least is done, so that
 * the parts take turns. What was read and did not stay comes again when nothing new stands on firm ground.
 */
export function inStretch(d: NextData, b: Belief, log: Logged[], s: Said, now: number): number | null {
  if (!holds(s)) return null;
  const has = walked(d, b, log, wayOf(s.way));
  const since = new Set(log.filter((l) => l.by !== "next" && l.at >= s.stretch.at).map((l) => readingOf(d, l.drill)));
  const off = (i: number) => (s.later[d.readings[i].id] ?? 0) > now;
  const among = new Set(partsOf(d, s.stretch).flatMap((p) => p.read));
  const way = left(d, b, log, s, now);
  if (way) return way.filter(isReading).find((i) => among.has(i)) ?? null;
  const lanes = lanesOf(d, active(s), wayOf(s.way));
  if (lanes.length > 1) {
    return turnOf(d, b, log, s, now, lanes.map((l): Lane => ({ ...l, read: l.read.filter((i) => among.has(i)), end: null })))?.step.of ?? null;
  }
  let best: number | null = null;
  let least = Infinity;
  partsOf(d, s.stretch).forEach((p, k) => {
    const left = p.read.filter((i) => !has(i) && !off(i));
    if (!left.length) return;
    const fresh = left.filter((i) => !since.has(i));
    const stands = (i: number) => d.readings[i].needs.every((j) => b.held[j] >= STANDS);
    // What was read and did not stay comes again before anything that needs it.
    const ready = fresh.find(stands) ?? left.find(stands);
    const i = ready ?? left[0];
    const turn = p.kind === "way" ? k : (p.read.length - fresh.length + 0.5) / p.read.length / (p.kind === "main" ? MAINLY : 1);
    const worth = turn + (ready === undefined ? 200 : fresh.includes(ready) ? 0 : 100);
    if (worth < least) [best, least] = [i, worth];
  });
  return best;
}

/** Of so many answers the subjects are counted to see what the reader is at. */
const LATELY = 40;
/** Below this it is hardly probable that the reader can follow a reading and that it is new. */
const OPEN = 0.08;
/**
 * What each subject is worth to this reader now. What they chose counts most. Without a choice it is what they
 * worked on lately, and a little less for each proposal there that they put off.
 */
export function drawn(d: NextData, log: Logged[], s: Said, now: number): number[] {
  const n = d.subjects.map(() => 0);
  const lately = log.slice(-LATELY).map((l) => readingOf(d, l.drill)).filter((i) => i >= 0);
  lately.forEach((i) => (n[d.readings[i].tree] += 1 / lately.length));
  const off = d.subjects.map(() => 0);
  d.readings.forEach((r) => (s.later[r.id] ?? 0) > now && off[r.tree]++);
  return d.subjects.map(({ id }, k) => (s.focus.length ? (s.focus.includes(id) ? 4 : 1) : 1 + n[k]) * 0.9 ** off[k]);
}

/**
 * What is left of the worth of a reading for somebody who has nothing of what helps with it. The plan asks only for what
 * nobody can do without, so the first reading on rings stands open to a beginner; but its examples are groups. At 0.7 the
 * draws of `believe` still decided for some beginners, and one more reading in the plan was enough to change the outcome.
 */
const UNHELPED = 0.6;
export const eased = (r: NextReading, b: Pick<Belief, "held">) => (r.helps?.length ? UNHELPED + ((1 - UNHELPED) * r.helps.reduce((n, i) => n + b.held[i], 0)) / r.helps.length : 1);

/** What to read next: the first, and at most two others, from other inquiries where there are any. */
export function choose(d: NextData, b: Belief, log: Logged[], s: Said, now: number): number[] {
  if (paused(s)) return [];
  const way = wayAll(d, s);
  const latest = log.length ? readingOf(d, log[log.length - 1].drill) : -1;
  const begun = latest < 0 ? null : d.readings[latest].inquiry;
  const subject = drawn(d, log, s, now);
  const worth = d.readings.map((r, i) => subject[r.tree] * (1 + 0.15 * Math.log2(1 + r.opens)) * (r.role === "spine" ? 1 : 0.75) * (r.inquiry === begun ? 1.15 : 1) * (way?.has(i) ? 6 : 1) * eased(r, b));
  const not = new Set(d.readings.flatMap((r, i) => ((s.later[r.id] ?? 0) > now ? [i] : [])));
  const all = proposals(b, { worth, not });
  // What the reader said they want comes first, as long as anything there is open, even if it is less certain to fit:
  // the way to their aim, in its order, or a subject they chose, and only then what that subject needs of others.
  const among = (set: Set<number>) => proposals(b, { worth, not: new Set([...not, ...d.readings.flatMap((_, i) => (set.has(i) ? [] : [i]))]) });
  const chosen = d.readings.flatMap((r, i) => (s.focus.includes(d.subjects[r.tree].id) ? [i] : []));
  // Within a subject they chose, the most probable is better than something elsewhere, even if they may have it already.
  const own = chosen.filter((i) => !not.has(i) && b.edge[i] > OPEN).sort((x, y) => b.edge[y] * worth[y] - b.edge[x] * worth[x]);
  const ahead = inStretch(d, b, log, s, now) ?? onWay(d, b, log, s, now);
  const [first] = [...(ahead !== null ? [ahead] : [...own, ...among(below(d, chosen))]), ...all];
  if (first === undefined) return [];
  const rest = [...new Set([...own, ...all])].filter((i) => i !== first);
  const out = [first];
  // With several goals the others are what the other goals would bring now, so that one can always change.
  const lanes = lanesOf(d, active(s), wayOf(s.way));
  if (lanes.length > 1)
    for (const l of lanes) {
      const of = l.way.has(first) ? undefined : turnOf(d, b, log, s, now, [l])?.step.of;
      if (of !== undefined && out.length < 3 && !out.includes(of)) out.push(of);
    }
  // The second is from another subject, if one has as much to offer, and the third from another inquiry.
  const other = rest.find((i) => d.readings[i].tree !== d.readings[first].tree && (!s.focus.length || s.focus.includes(d.subjects[d.readings[i].tree].id)));
  if (out.length < 2 && other !== undefined && b.edge[other] > 0.4) out.push(other);
  for (const i of [...rest.filter((i) => d.readings[i].inquiry !== d.readings[first].inquiry), ...rest])
    if (out.length < 3 && !out.includes(i) && (out.length < 2 || d.readings[i].inquiry !== d.readings[out[1]].inquiry || rest.length < 3)) out.push(i);
  return out;
}

/** So much must speak for a reading before something is built on it that is not on the way through the plan. */
const FIRM = 0.7;
/** For a step off the way it must be more, and the reader must have shown it: see `shown`. */
const SURE = 0.75;
/** What a proof stands on: places of readings, and the number of statements that no placed reading shows. */
export interface Rests {
  on: number[];
  unseen: number;
}
/**
 * What is believed about a reader, or null while too little is known to arrange a page for them. Enough is an assessment
 * that was not broken off at once, or 8 answers about 4 readings; what they say of a reading counts as an answer.
 */
export function knows(d: Placing, log: Logged[], s: Said, many?: number): Belief | null {
  const assessed = s.began !== null && s.ended !== null && log.filter((l) => l.by === "next" && l.at >= s.began! && l.at <= s.ended!).length >= FEWEST;
  const e = evidence(d, log, s);
  return assessed || (e.length >= 8 && new Set(e.map((x) => x.of)).size >= 4) ? believe(d.readings, farOf(d, s), e, many) : null;
}
/**
 * Proofs in the order in which this reader can follow them. First those of which they firmly have everything, all
 * together. Then the fewer things are probably lacking the better; of a statement that no reading shows nobody knows,
 * so it counts one half. Proofs that are nearly alike in this keep their order. If nothing is known of one of them,
 * those that are not ready cannot be compared and keep their order too.
 */
export function arrange(b: Belief, proofs: { id: string; needs: Rests | null }[]): { id: string; ready: boolean }[] {
  const N = b.nodes.length;
  const all = (on: number[]) => {
    let n = 0;
    for (let s = 0; s < b.many; s++) if (on.every((i) => b.sets[s * N + i])) n++;
    return n >= FIRM * b.many;
  };
  const blind = proofs.some((p) => !p.needs);
  const lacks = (r: Rests | null) => (blind || !r ? 0 : Math.round(2 * (r.on.reduce((sum, i) => sum + 1 - b.held[i], 0) + r.unseen / 2)));
  return proofs
    .map(({ id, needs }) => ({ id, ready: !!needs && !needs.unseen && all(needs.on), lacks: lacks(needs) }))
    .sort((x, y) => Number(y.ready) - Number(x.ready) || x.lacks - y.lacks)
    .map(({ id, ready }) => ({ id, ready }));
}
/** A number from 0 to 1 that stays the same for a day, so that a proposal does not change while one looks at it. */
function lot(id: string, day: number) {
  let h = 2166136261 ^ day;
  for (let i = 0; i < id.length; i++) h = Math.imul(h ^ id.charCodeAt(i), 16777619);
  h = Math.imul(h ^ (h >>> 15), 2246822507);
  return ((h ^ (h >>> 13)) >>> 0) / 4294967296;
}
/**
 * What the reader has given a sign of having: a good answer about it or about something that stands on it, or their word,
 * about the reading or about having come some way in its subject.
 */
function shown(d: NextData, log: Logged[], s: Said): Set<number> {
  const good = log.flatMap((l) => (l.result === "right" ? [readingOf(d, l.drill)] : [])).filter((i) => i >= 0);
  const far = farOf(d, s);
  return below(d, [...good, ...d.readings.flatMap((r, i) => (s.says[r.id]?.has || far[r.tree] ? [i] : []))]);
}
/**
 * One step deeper, or into another subject: from readings the reader firmly has and has given a sign of having, rather
 * from those they were at lately or that lie on the way to their aim. Among equals the day decides, so that all of them
 * have their turn.
 */
export function further(d: NextData, b: Belief, log: Logged[], s: Said, now: number, kind: Further["kind"]): Further | null {
  const way = wayAll(d, s);
  const lately = new Set(log.slice(-12).filter((l) => l.result !== "wrong").map((l) => readingOf(d, l.drill)));
  const day = Math.floor((now - new Date(now).getTimezoneOffset() * 60_000) / DAY);
  const signs = shown(d, log, s);
  let best: Further | null = null;
  let most = 0;
  for (const f of d.further) {
    if (f.kind !== kind || s.says[f.id]?.has || (s.later[f.id] ?? 0) > now || f.needs.some((n) => s.lacks.includes(n))) continue;
    const firm = Math.min(...f.from.map((i) => b.held[i]));
    if (firm < SURE || !f.from.every((i) => signs.has(i))) continue;
    const worth = firm * (f.from.some((i) => lately.has(i)) ? 1.3 : 1) * (way && f.from.some((i) => way.has(i)) ? 1.3 : 1) * (0.6 + 0.8 * lot(f.id, day));
    if (worth > most) [best, most] = [f, worth];
  }
  return best;
}

/** Readings to be asked about again, the most endangered first. What the next reading needs counts double. */
export function due(d: NextData, b: Belief, log: Logged[], now: number, next?: number): number[] {
  const needed = next === undefined ? null : below(d, [next]);
  return rests(d, log)
    .flatMap((r, i) => {
      // What was never there does not come back; it is read.
      if (!r || r.due > now || b.held[i] < 0.4) return [];
      return [{ i, worth: (1 - still(r, now) + (r.good ? 0 : 0.3)) * (needed?.has(i) ? 2 : 1) * (1 + 0.15 * Math.log2(1 + d.readings[i].opens)) }];
    })
    .sort((x, y) => y.worth - x.worth)
    .map((x) => x.i);
}

/** The question of a reading that was not asked for the longest time, among those the reader can understand. */
export function questionFor(d: NextData, of: number, log: Logged[], s: Said, since = Infinity): string | null {
  const when = (id: string) => log.findLast((l) => l.drill === id)?.at ?? 0;
  const can = d.readings[of].questions.filter((q) => !q.needs.some((n) => s.lacks.includes(n)) && when(q.id) < since);
  return can.length ? can.reduce((a, q) => (when(q.id) < when(a.id) ? q : a)).id : null;
}

/** A question that a review may ask, with what its writer marked. */
export interface Pooled {
  id: string;
  purpose: string;
  hard: 1 | 2 | 3;
  needs: string[];
}
/** Everything that may be asked about a reading, as `/next/questions/<reading>` gives it. */
export interface Asks {
  drills: DrillView[];
  pool: Pooled[];
  /** Statements to be written down from memory, as HTML, with a proof to compare. */
  recall: { atom: string; plain: string; question: string; statement: string; proof: string }[];
}
/**
 * The question for coming back to a reading. After one that went wrong it is another with the same purpose: the same
 * thing asked in other words. After one that went well it is a purpose not asked before, and a harder one each time.
 * The same question comes again only when there is no other.
 */
export function again(pool: Pooled[], log: Logged[], lacks: string[], now: number): Pooled | null {
  const ids = new Set(pool.map((q) => q.id));
  const own = log.filter((l) => ids.has(l.drill));
  const last = own.at(-1);
  const lastly = pool.find((q) => q.id === last?.drill);
  const met = new Set(own.map((l) => pool.find((q) => q.id === l.drill)!.purpose));
  const good = restOf(own.map((l) => ({ answer: ANSWER[l.result], at: l.at })))?.good ?? 0;
  const worth = (q: Pooled) => {
    const at = own.findLast((l) => l.drill === q.id)?.at;
    const old = at === undefined ? 20 : Math.min(15, (now - at) / DAY / 10);
    const fits = last && last.result !== "right" ? (q.purpose === lastly?.purpose ? 30 : 0) : met.has(q.purpose) ? 0 : 6;
    return old + fits - 4 * Math.abs(q.hard - Math.min(3, 1 + good)) - (q.id === last?.drill ? 60 : 0);
  };
  const can = pool.filter((q) => !q.needs.some((n) => lacks.includes(n)));
  return can.length ? can.reduce((a, q) => (worth(q) > worth(a) ? q : a)) : null;
}

/** A thing to do now. */
export type Item =
  | { kind: "back"; of: number }
  | { kind: "assess"; scope: string; why: "begin" | "doubt" | "reached" | "text" }
  | { kind: "read"; of: number }
  | { kind: "write"; of: number }
  | { kind: "step"; step: Further }
  | { kind: "work"; place: Place };
/** Minutes that each takes, but for a reading, which knows its own. */
export const TAKES = { back: 2, assess: 6, write: 10, step: 10 };
/** More than so many questions about old things in one go would be a chore. */
const MOST_BACK = 6;
/** After so many readings since the last assessment, or so many days with any, a few questions are worth their time. */
const CHECK = { readings: 12, days: 28 };

/** The subject about which most is doubtful: read since and answered only on its own page, or faded. Null if none is. */
export function mostDoubt(d: NextData, b: Belief, log: Logged[]): number | null {
  const own = byReading(d, log);
  const n = d.subjects.map(() => 0);
  d.readings.forEach((r, i) => {
    if (own[i].length && (own[i].every((l) => l.by !== "next") || (b.held[i] > 0.25 && b.held[i] < 0.75))) n[r.tree]++;
  });
  const most = Math.max(...n);
  return most > 0 ? n.indexOf(most) : null;
}
/**
 * The subject in which a check is due, or null. For invented learners (docs/proposals/next/evidence.md) it changes
 * little whether and when it comes, since every reading brings answers of its own. It stays, but seldom, for readers
 * who leave out the questions or learn elsewhere, which nobody has measured. It follows the work and
 * the calendar: after some readings, or after four weeks, also for somebody who comes back after a pause.
 */
export function doubtful(d: NextData, b: Belief, log: Logged[], s: Said, now: number): number | null {
  const check = nextCheck(d, log, s);
  return check && (!check.readings || now > check.at) ? mostDoubt(d, b, log) : null;
}
/** When the next check comes by itself: after so many more readings, or from this time on. */
export function nextCheck(d: Placing, log: Logged[], s: Said): { readings: number; at: number } | null {
  if (!log.length) return null;
  const since = s.ended ?? log[0].at - 1;
  const read = new Set(log.filter((l) => l.by !== "next" && l.at > since).map((l) => readingOf(d, l.drill)));
  read.delete(-1);
  return { readings: Math.max(0, CHECK.readings - read.size), at: since + CHECK.days * DAY };
}

/**
 * What to do now, in this order, for the minutes one has: first what is about to be lost, rather what the next
 * reading needs, from changing subjects; then, if it is worth it, a few questions; then something new; and with an
 * hour also something to write from memory, and a step off the way.
 */
export function today(d: NextData, b: Belief, log: Logged[], s: Said, now: number, minutes: number): Item[] {
  const out: Item[] = [];
  const [next] = choose(d, b, log, s, now);
  const back = due(d, b, log, now, next).slice(0, Math.min(MOST_BACK, Math.max(2, Math.round((minutes * 0.3) / TAKES.back))));
  // Neighbours from different subjects, or at least inquiries, as far as there are any.
  while (back.length) {
    const was = out.at(-1);
    const r = was?.kind === "back" ? d.readings[was.of] : null;
    let k = r ? back.findIndex((i) => d.readings[i].tree !== r.tree) : 0;
    if (k < 0) k = Math.max(0, back.findIndex((i) => d.readings[i].inquiry !== r!.inquiry));
    out.push({ kind: "back", of: back.splice(k, 1)[0] });
  }
  const own = byReading(d, log);
  const reached = holds(s) && s.stretch.parts.length > 0 && inStretch(d, b, log, s, now) === null && log.some((l) => l.by !== "next" && l.at > Math.max(s.ended ?? 0, s.stretch.at));
  if (reached) out.push({ kind: "assess", scope: "stretch", why: "reached" });
  const text = justRead(d, walked(d, b, log, wayOf(s.way)), log, s);
  if (text) out.push({ kind: "assess", scope: text, why: "text" });
  const way = left(d, b, log, s, now);
  const [step] = way ?? [];
  const { lane, step: { entry } = {} } = (way ? null : turnOf(d, b, log, s, now)) ?? {};
  // A journey has its larger texts in it, each in its place. On the last stretch to an entry nothing comes between.
  const work = !way ? entry ? null : larger(d, walked(d, b, log, wayOf(s.way)), log, s, now, next ?? null) : step !== undefined && !isReading(step) ? placeOf(step) : null;
  if (work) {
    out.push({ kind: "work", place: work });
    // It takes as long as a reading, so a short day holds only one of them.
    if (minutes < 45) return out;
  }
  if (entry) out.push({ kind: "step", step: { kind: "deepen", id: entry.id, href: entry.href, title: entry.title, why: whyEntry(lane!.end!, entry), from: entry.on, needs: [], last: true } });
  else if (next !== undefined) {
    const k = d.readings[next].tree;
    const known = d.readings.some((r, i) => r.tree === k && (own[i].length || s.says[r.id]));
    const doubt = doubtful(d, b, log, s, now);
    // Nothing is asked before a subject that needs nothing and in which one says one has not begun, or that one studies from scratch.
    const said = farOf(d, s)[k] ?? 0;
    if (!known && !s.fresh?.[d.subjects[k].id] && (said > 0 || d.readings.some((r) => r.tree === k && r.needs.some((j) => d.readings[j].tree !== k && !own[j].length)))) out.push({ kind: "assess", scope: `${said > 0 ? "tree" : "before"}:${d.subjects[k].id}`, why: "begin" });
    else if (doubt !== null && !reached) out.push({ kind: "assess", scope: `check:${d.subjects[doubt].id}`, why: "doubt" });
    out.push({ kind: "read", of: next });
  }
  if (minutes >= 45) {
    // Met some days ago, and never yet written down without the page.
    const write = d.readings.flatMap((r, i) => {
      const at = own[i].at(-1)?.at ?? 0;
      return r.recall && at && now - at > 2 * DAY && b.held[i] >= 0.5 && !own[i].some((l) => l.drill.includes("/from-memory")) ? [{ i, at }] : [];
    });
    if (write.length) out.push({ kind: "write", of: write.sort((x, y) => y.at - x.at)[0].i });
    const day = Math.floor(now / DAY);
    const step = further(d, b, log, s, now, day % 2 ? "expand" : "deepen") ?? further(d, b, log, s, now, day % 2 ? "deepen" : "expand");
    if (step) out.push({ kind: "step", step });
  }
  return out;
}
export const answers = () => drilled().log;
