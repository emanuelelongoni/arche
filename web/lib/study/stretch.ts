// The larger goal of the next weeks: a few inquiries, each with the readings that are still lacking. On the way to an aim
// they are the next pieces of it. For somebody who studies everything they are a mix: mostly one thing and what goes on
// from it, with something close to it from another subject, and something far away. No page and no browser is needed here.
import type { Logged } from "./drilled";
import type { Belief } from "./known";
import { goalsOf, lanesOf, turn } from "./goals.ts";
import { active, asked, drawn, eased, holds, inStretch, left, metEntry, onLast, partsOf, pastOf, paused, readingOf, say, walked, type Kind, type NextData, type Said, type Stretch } from "./next.ts";
import { EVERYTHING, inquiry, legs, wayOf, wayTo } from "./way.ts";

/** Readings for each part. Twelve in all are about three weeks for somebody who reads one on most days. */
export type Mix = Record<Exclude<Kind, "way">, number>;
export const MIX: Mix = { main: 5, deeper: 3, near: 2, far: 2 };
const ROOM = 12;
/** So probable must be what a part stands on. A goal for weeks needs firmer ground than the proposal for a day. */
const FIRM = 0.75;
/** So few readings that a later part needs are done on the way to it. */
const SMALL = 2;

/** How close inquiries lie to one another, from 0 to 1. */
export interface Near {
  of: (a: string, b: string) => number;
  /** Whether a reading of one of them needs, helps or leads to one of the other. */
  joined: (a: string, b: string) => boolean;
}
const measured = new WeakMap<object, Near>();
/**
 * Counted from what the authors of the plan wrote down: which readings need or help one another, and which steps lead from
 * one to another. Inquiries that are joined so themselves are closest; otherwise it counts how closely their subjects are.
 */
export function nearness(d: NextData): Near {
  const was = measured.get(d.readings);
  if (was) return was;
  const tree = new Map(d.readings.map((r) => [r.inquiry, r.tree]));
  const [direct, trees] = [new Map<string, number>(), new Map<string, number>()];
  const key = (a: string | number, b: string | number) => (a < b ? `${a} ${b}` : `${b} ${a}`);
  const add = (m: Map<string, number>, k: string, n: number) => m.set(k, (m.get(k) ?? 0) + n);
  const join = (a: string, b: string, n: number) => {
    if (a === b) return;
    add(direct, key(a, b), n);
    if (tree.get(a) !== tree.get(b)) add(trees, key(tree.get(a)!, tree.get(b)!), n);
  };
  d.readings.forEach((r) => {
    r.needs.forEach((j) => join(r.inquiry, d.readings[j].inquiry, 1));
    r.helps?.forEach((j) => join(r.inquiry, d.readings[j].inquiry, 0.7));
  });
  for (const f of d.further) {
    const from = d.readings[f.from[0]].inquiry;
    const to = f.id.includes("/") ? f.id.slice(0, f.id.indexOf("/")) : "";
    const there = d.subjects.findIndex((t) => t.title === f.in);
    if (tree.has(to)) join(from, to, 0.7);
    else if (there >= 0 && there !== tree.get(from)) add(trees, key(tree.get(from)!, there), 0.7);
  }
  const size = d.subjects.map((_, k) => d.readings.filter((r) => r.tree === k).length);
  // As a share of what the smaller of the two subjects has, so that a large subject is not close to everything.
  const share = (a: number, b: number) => (trees.get(key(a, b)) ?? 0) / Math.max(5, Math.min(size[a], size[b]));
  const most = Math.max(1e-9, ...d.subjects.flatMap((_, a) => d.subjects.map((_, b) => (a < b ? share(a, b) : 0))));
  const out: Near = {
    of: (a, b) => {
      const [x, y] = [tree.get(a)!, tree.get(b)!];
      const own = Math.min(1, (direct.get(key(a, b)) ?? 0) / 2);
      return 0.6 * own + 0.4 * (x === y ? 1 : share(x, y) / most);
    },
    joined: (a, b) => direct.has(key(a, b)),
  };
  measured.set(d.readings, out);
  return out;
}

/** The next pieces of the way to an aim, as many as fit in the room. */
function onward(d: NextData, lacks: (i: number) => boolean, s: Said): Stretch["parts"] {
  const out: { inquiry: string; read: number[] }[] = [];
  let before: number[] = [];
  let room = ROOM;
  const all = legs(d, s.goal, wayOf(s.way)).map((l) => ({ inquiry: l.inquiry, read: l.read.filter(lacks) })).filter((l) => l.read.length);
  all.forEach((l, k) => {
    if (room <= 0) return;
    const read = [...before, ...l.read].slice(0, room);
    if (l.read.length <= SMALL && k < all.length - 1 && read.length < room && before.length < SMALL) return void (before = read);
    before = [];
    room -= read.length;
    const same = out.find((x) => x.inquiry === l.inquiry);
    if (same) same.read.push(...read);
    else out.push({ inquiry: l.inquiry, read });
  });
  return out.map((p) => ({ inquiry: p.inquiry, kind: "way", read: p.read.map((i) => d.readings[i].id) }));
}

/** The next steps to several goals, in the turns in which they will come, as many as fit in the room. */
function abreast(d: NextData, b: Belief, lacks: (i: number) => boolean, log: Logged[], s: Said, now: number): Stretch["parts"] {
  const journey = left(d, b, log, s, now)?.filter((x) => typeof x === "number");
  const lanes = lanesOf(d, active(s), wayOf(s.way));
  const past = pastOf(d, log, s);
  const done = new Set<number | string>();
  const out: Stretch["parts"] = [];
  for (let room = ROOM; room > 0; ) {
    const at = journey?.shift();
    const next = journey ? (at === undefined ? null : { step: { of: at, entry: undefined } }) : turn(d, lanes, (i) => !lacks(i) || done.has(i), (id) => (s.later[id] ?? 0) > now, (id) => done.has(id) || metEntry(s, { id }), past, s.turns === "one");
    if (!next) break;
    const x = next.step.of ?? next.step.entry.id;
    done.add(x);
    past.push(x);
    if (typeof x === "string") continue;
    room--;
    const { inquiry, id } = d.readings[x];
    const same = out.find((p) => p.inquiry === inquiry);
    if (same) same.read.push(id);
    else out.push({ inquiry, kind: "way", read: [id] });
  }
  return out;
}

/** For whoever studies everything, or the subjects they chose: a mix of going on and going wide. */
function mixed(d: NextData, b: Belief, lacks: (i: number) => boolean, log: Logged[], s: Said, now: number, mix: Mix): Stretch["parts"] {
  const near = nearness(d);
  const subject = drawn(d, log, s, now);
  const lately = log.slice(-12).map((l) => readingOf(d, l.drill)).filter((i) => i >= 0);
  const last = new Set(lately.map((i) => d.readings[i].inquiry));
  const own = new Map<string, number[]>();
  d.readings.forEach((r, i) => own.set(r.inquiry, [...(own.get(r.inquiry) ?? []), i]));
  const have = new Set(d.readings.flatMap((_, i) => (b.held[i] >= FIRM || (!lacks(i) && !((s.later[d.readings[i].id] ?? 0) > now)) ? [i] : [])));
  const taken = new Set<string>();
  /** What could be read of an inquiry one after the other, given what is there and what the stretch brings before. */
  const row = (q: string, most: number) => {
    const spine = new Set(inquiry(d, q));
    const list = own.get(q)!.filter(lacks).sort((x, y) => Number(spine.has(y)) - Number(spine.has(x)) || x - y);
    const there = new Set(have);
    const out: number[] = [];
    for (let more = true; more && out.length < most; ) {
      const i = list.find((i) => !there.has(i) && d.readings[i].needs.every((j) => there.has(j)));
      more = i !== undefined;
      if (more) (out.push(i!), there.add(i!));
    }
    return out;
  };
  const parts: { inquiry: string; kind: Kind; read: number[] }[] = [];
  const take = (kind: Exclude<Kind, "way">, most: number, worth: (q: string, tree: number, read: number[]) => number) => {
    let best: { inquiry: string; kind: Kind; read: number[] } | null = null;
    let top = 0;
    for (const [q, all] of own) {
      if (taken.has(q)) continue;
      const read = row(q, most);
      if (!read.length) continue;
      const first = d.readings[read[0]];
      const begun = all.some((i) => !lacks(i));
      const w =
        subject[first.tree] *
        (1 + 0.15 * Math.log2(1 + first.opens)) *
        eased(first, { held: d.readings.map((_, i) => (have.has(i) ? 1 : b.held[i])) }) *
        // Too little to be a part, unless it brings something to its end.
        (read.length >= Math.min(most, 2) || begun ? 1 : 0.5) *
        // Probably new, and what it needs probably there.
        Math.min(1, ...first.needs.map((i) => b.held[i] + (parts.some((p) => p.read.includes(i)) ? 1 : 0))) ** 2 *
        (1 - b.held[read[0]]) *
        (last.has(q) ? 1.6 : begun ? 1.25 : 1) *
        worth(q, first.tree, read);
      if (w > top) [best, top] = [{ inquiry: q, kind, read }, w];
    }
    if (!best) return null;
    parts.push(best);
    taken.add(best.inquiry);
    best.read.forEach((i) => have.add(i));
    return best;
  };
  // Several subjects were chosen: then the second of them is no trifle beside the first.
  if (s.focus.length > 1) mix = { main: mix.main - 1, deeper: mix.deeper - 1, near: mix.near + 2, far: mix.far };
  const wanted = (tree: number) => !s.focus.length || s.focus.includes(d.subjects[tree].id);
  const main = take("main", mix.main, (_, t) => (wanted(t) ? 1 : 0.01));
  if (!main) return [];
  const here = d.readings[main.read[0]].tree;
  const uses = new Set(main.read);
  if (mix.deeper) take("deeper", mix.deeper + mix.main - main.read.length, (q, t, read) => (t === here || near.joined(q, main.inquiry) ? near.of(q, main.inquiry) * (read.some((i) => d.readings[i].needs.some((j) => uses.has(j))) ? 2 : 1) : 0));
  const others = (t: number) => t !== here && !parts.some((p) => p.kind !== "main" && d.readings[p.read[0]].tree === t);
  // Somebody who chose one subject wants that one: then there is something near, and nothing far.
  if (mix.near) take("near", mix.near, (q, t) => (others(t) ? (0.05 + near.of(q, main.inquiry)) * (wanted(t) ? 1 : 0.15) : 0));
  if (mix.far && (!s.focus.length || s.focus.length > 2)) take("far", mix.far, (q, t) => (others(t) && wanted(t) ? 1.1 - near.of(q, main.inquiry) : 0));
  return parts.map((p) => ({ ...p, read: p.read.map((i) => d.readings[i].id) }));
}

/** Lays out the next weeks. */
export function compose(d: NextData, b: Belief, log: Logged[], s: Said, now: number, mix = MIX): Stretch {
  if (paused(s)) return { at: now, parts: [] };
  // The last stretch to an entry has no readings, and nothing else shall come between.
  if (active(s).length < 2 && onLast(d, b, log, s, now)) return { at: now, parts: [] };
  const has = walked(d, b, log, wayOf(s.way));
  const lacks = (i: number) => !has(i) && !((s.later[d.readings[i].id] ?? 0) > now);
  const [goal, ...more] = active(s);
  const way = more.length || left(d, b, log, s, now) ? abreast(d, b, lacks, log, s, now) : goal ? onward(d, lacks, { ...s, goal }) : [];
  return { at: now, parts: way.length ? way : mixed(d, b, lacks, log, s, now, mix) };
}
/** Whether it is time for a new one: there is none, the reader wants something else, or it was reached and looked at. */
export function over(d: NextData, b: Belief, log: Logged[], s: Said, now: number): boolean {
  if (!holds(s) || !partsOf(d, s.stretch).length) return true;
  if (inStretch(d, b, log, s, now) !== null) return false;
  const last = log.findLast((l) => l.by !== "next")?.at ?? 0;
  return last <= s.stretch.at || (s.ended ?? 0) >= last;
}

/** In the browser: what the reader said, with a stretch that holds. It is laid out anew when it is time, and kept if there is anything in it. */
export function settled(d: NextData, b: Belief, log: Logged[], s: Said, now: number): Said {
  if (!asked(s) || (s.began && !s.ended) || !over(d, b, log, s, now)) return s;
  const x = { ...s, stretch: compose(d, b, log, s, now) };
  return inStretch(d, b, log, x, now) === null ? { ...s, stretch: null } : say((y) => void (y.stretch = x.stretch));
}

export interface Part {
  inquiry: string;
  kind: Kind;
  read: { of: number; state: "done" | "now" | "again" | "off" | "open" }[];
  minutes: number;
}
export interface Progress {
  parts: Part[];
  done: number;
  all: number;
  /** For what is left of the stretch. */
  minutes: number;
  reached: boolean;
  /** How much of the whole aim is there, for each subject it goes through. */
  whole: { tree: number; had: number; all: number }[];
}
/** What is done and what is left, of these weeks and of the whole. */
export function progress(d: NextData, b: Belief, log: Logged[], s: Said, now: number): Progress | null {
  if (!holds(s)) return null;
  const has = walked(d, b, log, wayOf(s.way));
  const next = inStretch(d, b, log, s, now);
  const since = new Set(log.filter((l) => l.by !== "next" && l.at >= s.stretch.at).map((l) => readingOf(d, l.drill)));
  const parts = partsOf(d, s.stretch).map((p): Part => {
    const read = p.read.map((of) => ({ of, state: has(of) ? ("done" as const) : (s.later[d.readings[of].id] ?? 0) > now ? ("off" as const) : of === next ? ("now" as const) : since.has(of) ? ("again" as const) : ("open" as const) }));
    return { inquiry: p.inquiry, kind: p.kind, read, minutes: read.reduce((n, r) => n + (r.state === "done" || r.state === "off" ? 0 : d.readings[r.of].minutes), 0) };
  });
  const all = parts.flatMap((p) => p.read);
  const goals = goalsOf(s).filter((g) => g !== EVERYTHING);
  const whole = goals.length ? [...new Set(goals.flatMap((g) => [...wayTo(d, g)]))] : d.readings.flatMap((r, i) => (!s.focus.length || s.goal === EVERYTHING || s.focus.includes(d.subjects[r.tree].id) ? [i] : []));
  return {
    parts,
    done: all.filter((r) => r.state === "done").length,
    all: all.length,
    minutes: parts.reduce((n, p) => n + p.minutes, 0),
    reached: next === null,
    whole: d.subjects.flatMap((_, tree) => {
      const l = whole.filter((i) => d.readings[i].tree === tree);
      return l.length ? [{ tree, had: l.filter(has).length, all: l.length }] : [];
    }),
  };
}
