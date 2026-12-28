// A path to what a reader wants, as one can look at it: a few stations, each with a reason, what they have already
// behind them and what is next in front of them. It needs no page and no browser. The way itself is in way.ts.
import type { Logged } from "./drilled";
import type { Belief } from "./known";
import { goalsOf, lanesOf, turn } from "./goals.ts";
import { active, byReading, metEntry, onLast, onWay, pastOf, today, walked, whyEntry, type Further, type Item, type NextData, type Said } from "./next.ts";
import { endingTo, EVERYTHING, legs, stops, wayOf, wayTo, type Entry, type Leg, type Way } from "./way.ts";

export interface Station {
  /** Its first reading, `inquiry/reading`. */
  id: string;
  /** Where to go: the first reading that is lacking. */
  href: string;
  /** As HTML, like all texts here. */
  title: string;
  /** What it gives to the aim, in a sentence or two. */
  why: string;
  /** For the readings that are lacking; of a station behind, for all of it. */
  minutes: number;
  state: "behind" | "now" | "ahead";
  /** Its readings, in their order. */
  read: { of: number; has: boolean }[];
  /** What one can do after it. */
  able?: string;
  /** Something to look at from here, off the way. */
  view?: Further;
}
/** An entry of the library behind the last reading. */
export interface Last extends Entry {
  /** What it gives to the way, as HTML. */
  why: string;
  has: boolean;
  now: boolean;
}
export interface Path {
  goal: { id: string; title: string; why: string };
  way: Way;
  stations: Station[];
  /** If the aim is an entry that no reading shows: what is left behind the stations, up to that entry. */
  last: Last[];
  now: Item[];
  /** Whether everything the aim asks for seems to be there. */
  reached: boolean;
  /** Readings on the whole way, how many of them the reader seems to have, and minutes for the others and for the entries that are left. */
  all: number;
  had: number;
  minutes: number;
}

/** So many stations at most. More would be a list and no path. */
const MOST = 9;
/** With fewer, an inquiry is shown reading by reading. */
const FEW = 5;
/** Of what lies behind only the last ones are shown. */
const BEHIND = 2;
/** So few readings that a written station needs are done on the way to it, without a station of their own. */
const SMALL = 2;

/** The name of an aim, its question, and what one gets there. */
export function aim(d: NextData, goal: string | null): { id: string; title: string; question: string; why: string } | null {
  if (goal === EVERYTHING) return { id: goal, title: "All of Archē", question: "What is there to know?", why: `${d.readings.length} readings in ${d.subjects.length} subjects, a few weeks' work at a time.` };
  const end = endingTo(d, goal);
  if (end) {
    const n = end.last.length;
    const open = end.last.filter((e) => e.open);
    const some = open.slice(0, 3).map((e) => `“${e.title}”`);
    const why = !n
      ? `The reading “${d.readings[end.on[0]].title}” shows it.`
      : (end.on.length ? (n === 1 ? "After the readings you read it in the library itself." : `After the readings ${n} entries of the library lead there, one after the other.`) : n === 1 ? "No reading leads there yet, but you can read it in the library now." : `No reading leads there yet, only ${n} entries of the library, one after the other.`) +
        (open.length ? ` What comes before ${some.join(", ")}${open.length > 3 ? ` and ${open.length - 3} more` : ""} is not all written down, so something may be missing on the way.` : "");
    return { id: goal!, title: end.title, question: end.title, why };
  }
  if (!goal || !stops(d, goal).length) return null;
  const id = goal.slice(goal.indexOf(":") + 1);
  if (goal.startsWith("idea:")) {
    const x = d.ideas.find((x) => x.id === id)!;
    return { id: goal, title: x.title, question: x.question, why: x.about };
  }
  if (goal.startsWith("subject:")) {
    const t = d.subjects.find((t) => t.id === id)!;
    const n = stops(d, goal).length;
    return { id: goal, title: t.title, question: `What is there to know of ${t.title.toLowerCase()}?`, why: `The whole subject as far as Archē has it: ${n} ${n === 1 ? "question" : "questions"}, each with its readings.` };
  }
  if (goal.startsWith("read:")) {
    const r = d.readings.find((r) => r.id === id)!;
    return { id: goal, title: r.title, question: r.title, why: r.able ? `After it you can ${r.able}.` : "" };
  }
  const q = d.inquiries.find((q) => q.id === goal)!;
  return { id: goal, title: q.title, question: q.question, why: q.answer };
}

interface Part extends Leg {
  /** Several inquiries under one name, if some were joined. */
  names: string[];
  /** Whether it is one reading of an inquiry, and goes by the name of the reading. */
  one?: boolean;
}
/** Of several inquiries in a row the first and the last are named. */
const named = (l: string[]) => (l.length > 1 ? `${l[0]}, ${l.length > 2 ? "and on to" : "and"} ${l.at(-1)}` : l[0]);

/** One may come back to an inquiry later on the way. Then the later station says so, and no name stands twice. */
const apart = (list: Station[]): Station[] => {
  const met = new Map<string, number>();
  return list.map((x) => {
    const n = (met.get(x.title) ?? 0) + 1;
    met.set(x.title, n);
    return n === 1 ? x : { ...x, title: `${n === 2 ? "More on" : "Still more on"} “${x.title}”` };
  });
};

/** The path to one goal, the first one unless another is named. If it is the turn of another goal, no station is the one of now. */
export function pathOf(d: NextData, b: Belief, log: Logged[], s: Said, now: number, minutes = 30, goal = s.goal): Path | null {
  const to = aim(d, goal);
  if (!to || to.id === EVERYTHING) return null;
  const way = wayOf(s.way);
  const next = onWay(d, b, log, s, now);
  const has = walked(d, b, log, way);
  const cost = (l: number[]) => l.reduce((sum, i) => sum + d.readings[i].minutes, 0);
  const lacks = (p: Leg) => p.read.filter((i) => !has(i));
  const open = (i: number) => !has(i) && !((s.later[d.readings[i].id] ?? 0) > now);
  const name = (l: Leg) => d.inquiries.find((q) => q.id === l.inquiry)!.title;

  const all: Part[] = legs(d, goal, way).map((l) => ({ ...l, read: [...l.read], names: [name(l)] }));
  const walk = [...new Set(all.flatMap((l) => l.read))];
  const last = all.at(-1);
  const end = endingTo(d, goal);
  const entry = onLast(d, b, log, s, now);
  const entries = (end?.last ?? []).map((e): Last => ({ ...e, why: whyEntry(end!, e), has: metEntry(s, e), now: e.id === entry?.id }));
  // The destination stays in front, whatever one has of it, until nothing is lacking.
  const behind = all.filter((l) => !lacks(l).length && (l !== last || !walk.some(open)));
  const ahead = all.filter((l) => !behind.includes(l));
  const join = (a: Part, z: Part): Part => (z.title || a.title ? { ...(z.title ? z : a), read: [...a.read, ...z.read] } : { ...z, read: [...a.read, ...z.read], names: [...new Set([...a.names, ...z.names])] });
  // A little that a written station needs is done on the way to it.
  for (let k = ahead.length - 1; k > 0; k--) {
    let room = SMALL;
    while (ahead[k].title && k > 0 && !ahead[k - 1].title && lacks(ahead[k - 1]).length <= room) {
      room -= lacks(ahead[k - 1]).length;
      ahead.splice(k - 1, 2, join(ahead[k - 1], ahead[k]));
      k--;
    }
  }
  const shown = behind.slice(-BEHIND);
  // Too few: an inquiry has a station for each of its readings.
  for (const list of [ahead, shown])
    for (let k = list.length - 1; k >= 0 && shown.length + ahead.length < FEW; k--)
      if (!list[k].title && list[k].read.length > 1 && shown.length + ahead.length + list[k].read.length - 1 <= MOST) list.splice(k, 1, ...list[k].read.map((i) => ({ ...list[k], read: [i], one: true })));
  // Too many: the shortest neighbours are joined, rather far away than near, and never the first or the last one.
  while (shown.length + ahead.length > MOST) {
    let best = -1;
    let least = Infinity;
    for (let k = 1; k < ahead.length - 2; k++) {
      const [x, y] = [ahead[k], ahead[k + 1]];
      const size = (cost(lacks(x)) + cost(lacks(y))) * (1 + 2 / k) * (d.readings[x.read[0]].tree === d.readings[y.read[0]].tree ? 1 : 2) * (x.title && y.title ? 100 : 1);
      if (size < least) [best, least] = [k, size];
    }
    if (best < 0) break;
    ahead.splice(best, 2, join(ahead[best], ahead[best + 1]));
  }

  const place = new Map(walk.map((i, k) => [i, k]));
  /** What a later reading takes from these, in the words of whoever designed it. */
  const reason = (own: number[]): string => {
    let best = "";
    let most = -1;
    for (const r of walk) {
      if (own.includes(r)) continue;
      d.readings[r].needs.forEach((j, k) => {
        const text = d.readings[r].because[k];
        if (!text || !own.includes(j)) return;
        // Rather something that is still to come, near the end of the station, and wanted soon.
        const worth = (has(r) ? 0 : 1000) + (has(j) ? 0 : 200) + own.indexOf(j) - place.get(r)! / 10;
        if (worth > most) [best, most] = [`For “${d.readings[r].title}” you need this: ${text}`, worth];
      });
    }
    return best;
  };
  const station = (p: Part, state: Station["state"]): Station => {
    const left = lacks(p);
    const at = left[0] ?? p.read[0];
    const end = p === ahead.at(-1) || (state === "behind" && p === last);
    const views = way === "views" ? d.further.find((f) => f.from.some((i) => p.read.includes(i)) && f.from.every((i) => has(i) || p.read.includes(i)) && !f.needs.some((n) => s.lacks.includes(n)) && !s.says[f.id]?.has) : undefined;
    return {
      id: d.readings[p.read[0]].id,
      href: d.readings[at].href,
      title: p.title ?? (p.one ? d.readings[p.read[0]].title : named(p.names)),
      why: p.why ?? (end && !p.one && !goal!.startsWith("subject:") && !entries.length ? "This is what you wanted to understand." : reason(p.read) || (p.one && d.readings[at].able ? `After it you can ${d.readings[at].able}.` : "") || d.inquiries.find((q) => q.id === p.inquiry)!.answer || (d.readings[at].able ? `After it you can ${d.readings[at].able}.` : "It is on the way to where you want to go.")),
      minutes: cost(left.length ? left : p.read),
      state,
      read: p.read.map((of) => ({ of, has: has(of) })),
      able: d.readings[p.read.findLast((i) => d.readings[i].able) ?? at].able,
      ...(views && { view: views }),
    };
  };
  const nowIn = next === null ? -1 : ahead.findIndex((p) => p.read.includes(next));
  return {
    goal: { id: to.id, title: to.title, why: to.why },
    way,
    stations: apart([...shown.map((p) => station(p, "behind")), ...ahead.map((p, k) => station(p, k === nowIn ? "now" : "ahead"))]),
    last: entries,
    now: today(d, b, log, s, now, minutes),
    reached: !ahead.length && entries.every((e) => e.has),
    all: walk.length,
    had: walk.filter(has).length,
    minutes: cost(walk.filter((i) => !has(i))) + entries.reduce((n, e) => n + (e.has ? 0 : e.minutes), 0),
  };
}

/** One thing on the way: a reading by its place, or an entry of the library. */
export interface Step {
  /** `inquiry/reading`, or the name of the entry. */
  id: string;
  of?: number;
  entry?: Entry;
  /** As HTML. */
  title: string;
  href: string;
  minutes: number;
  state: "done" | "now" | "off" | "open";
  /** How many steps stand below it, one on the other. */
  height: number;
  /** The goals on whose ways it lies. */
  for: string[];
}
/** The whole way as an order: what may be done side by side, and what has to wait for what. */
export interface Journey {
  steps: Step[];
  /** From a step to one directly below it, by their places, with what it takes from there, as HTML. Ties that others imply are left out. */
  ties: { from: number; to: number; why: string }[];
}
/** The way to all goals, as one order in which each thing stands once. Those that rest are in it too. */
export function journey(d: NextData, b: Belief, log: Logged[], s: Said, now: number): Journey | null {
  const way = wayOf(s.way);
  const goals = goalsOf(s).flatMap((goal) => (goal !== EVERYTHING && aim(d, goal) ? [{ goal, read: new Set(legs(d, goal, way).flatMap((l) => l.read)), last: endingTo(d, goal)?.last ?? [] }] : []));
  if (!goals.length) return null;
  const has = walked(d, b, log, way);
  const [next, entry] = [onWay(d, b, log, s, now), onLast(d, b, log, s, now)];
  const walk = [...new Set(goals.flatMap((g) => [...g.read]))];
  const last = [...new Map(goals.flatMap((g) => g.last.map((e) => [e.id, { e, end: g.last }] as const)).reverse()).values()].reverse();
  const at = new Map<number | string, number>([...walk, ...last.map((x) => x.e.id)].map((x, k) => [x, k]));
  const state = (id: string, done: boolean, isNow: boolean): Step["state"] => (done ? "done" : isNow ? "now" : (s.later[id] ?? 0) > now ? "off" : "open");
  const steps: Step[] = [
    ...walk.map((of) => {
      const { id, title, href, minutes } = d.readings[of];
      return { id, of, title, href, minutes, state: state(id, has(of), of === next), height: 0, for: goals.filter((g) => g.read.has(of)).map((g) => g.goal) };
    }),
    ...last.map(({ e }) => ({ id: e.id, entry: e, title: e.title, href: e.href, minutes: e.minutes, state: state(e.id, metEntry(s, e), e.id === entry?.id), height: 0, for: goals.filter((g) => g.last.some((x) => x.id === e.id)).map((g) => g.goal) })),
  ];
  const direct = [
    ...walk.map((i) => d.readings[i].needs.map((j, k) => ({ to: at.get(j)!, why: d.readings[i].because[k] ?? "" }))),
    ...last.map(({ e, end }) => [...e.on.map((j) => ({ to: at.get(j)!, why: "" })), ...e.needs.map((n) => ({ to: at.get(end[n.to].id)!, why: n.why }))]),
  ];
  const under: Set<number>[] = [];
  const ties: Journey["ties"] = [];
  const height: number[] = [];
  // What a step needs comes first, wherever it stands in the list.
  const climb = (from: number) => {
    if (under[from]) return;
    const l = direct[from];
    l.forEach((n) => climb(n.to));
    under[from] = new Set(l.flatMap((n) => [n.to, ...under[n.to]]));
    height[from] = l.length ? 1 + Math.max(...l.map((n) => height[n.to])) : 0;
  };
  direct.forEach((l, from) => {
    climb(from);
    steps[from].height = height[from];
    ties.push(...l.filter((n) => !l.some((m) => under[m.to].has(n.to))).map((n) => ({ from, ...n })));
  });
  return { steps, ties };
}

/** One of several goals, beside the others. */
export interface Abreast {
  id: string;
  /** As HTML. */
  title: string;
  /**
   * `now`: the next step is for it. `open`: it waits for its turn. `rest`: the reader lets it rest. `within`: it lies on the
   * way to another goal and is reached before that one, without a step of its own. `reached`: all it asks for seems to be there.
   */
  state: "now" | "open" | "rest" | "within" | "reached";
  within?: string;
  /** Readings on its way, and how many of them the reader seems to have. */
  all: number;
  had: number;
  /** For what is left of it alone. */
  minutes: number;
  /** Minutes until it is reached, if all goals go on as they do now; null while it rests, or if something on its way was put off. */
  until: number | null;
  /** How many steps that are left also serve another goal, for each one with which it shares any. */
  shares: { with: string; steps: number }[];
}
export interface Goals {
  goals: Abreast[];
  /** Everything on the ways to the goals, each reading once. */
  all: number;
  had: number;
  /** For what is left, each thing once, without what lies only on the way to goals that rest. */
  minutes: number;
  /** The same if each of those goals were studied without the others. The difference is what they share. */
  apart: number;
  /** The next steps, in the order in which they will come if nothing changes: places of readings, or names of entries. */
  order: (number | string)[];
}
/** All goals of the reader side by side: how they lie to one another, and when each of them will be reached. */
export function goals(d: NextData, b: Belief, log: Logged[], s: Said, now: number): Goals | null {
  const way = wayOf(s.way);
  const has = walked(d, b, log, way);
  const off = (id: string) => (s.later[id] ?? 0) > now;
  const list = goalsOf(s).flatMap((goal) => {
    const to = goal === EVERYTHING ? null : aim(d, goal);
    if (!to) return [];
    const read = [...new Set(legs(d, goal, way).flatMap((l) => l.read))];
    const last = endingTo(d, goal)?.last ?? [];
    const left = [...read.filter((i) => !has(i)), ...last.filter((e) => !metEntry(s, e)).map((e) => e.id)];
    return [{ to, read, left, last }];
  });
  if (!list.length) return null;
  const cost = new Map<number | string, number>(list.flatMap((g) => [...g.read.map((i) => [i, d.readings[i].minutes] as const), ...g.last.map((e) => [e.id, e.minutes] as const)]));
  const sum = (l: Iterable<number | string>) => [...l].reduce<number>((n, x) => n + cost.get(x)!, 0);
  const lanes = lanesOf(d, active(s), way);
  // Go on as today, until nothing is left.
  const past = pastOf(d, log, s);
  const done = new Set<number | string>();
  const order: (number | string)[] = [];
  const reached = new Map<string, number>();
  let spent = 0;
  let first: string | null = null;
  for (;;) {
    for (const g of list) if (!reached.has(g.to.id) && g.left.every((x) => done.has(x))) reached.set(g.to.id, spent);
    const next = turn(d, lanes, (i) => has(i) || done.has(i), off, (id) => done.has(id) || metEntry(s, { id }), past, s.turns === "one");
    if (!next) break;
    first ??= next.lane.goal;
    const x = next.step.of ?? next.step.entry.id;
    done.add(x);
    past.push(x);
    order.push(x);
    spent += cost.get(x)!;
  }
  const going = list.filter((g) => !s.rest?.includes(g.to.id));
  return {
    goals: list.map((g): Abreast => {
      const { id, title } = g.to;
      const over = lanes.find((l) => l.within.includes(id))?.goal;
      const state = !g.left.length ? "reached" : s.rest?.includes(id) ? "rest" : over ? "within" : id === first ? "now" : "open";
      const own = new Set(g.left);
      return {
        id,
        title,
        state,
        ...(state === "within" && { within: over }),
        all: g.read.length,
        had: g.read.filter(has).length,
        minutes: sum(g.left),
        until: state === "rest" ? null : (reached.get(id) ?? null),
        shares: list.flatMap((x) => (x === g ? [] : [{ with: x.to.id, steps: x.left.filter((i) => own.has(i)).length }])).filter((x) => x.steps),
      };
    }),
    all: new Set(list.flatMap((g) => g.read)).size,
    had: new Set(list.flatMap((g) => g.read.filter(has))).size,
    minutes: sum(new Set(going.flatMap((g) => g.left))),
    apart: going.reduce((n, g) => n + sum(g.left), 0),
    order,
  };
}

/** How long a way is, in words. The minutes are a guess, so nothing finer is said. */
export function long(minutes: number): string {
  if (minutes < 90) return "an evening";
  if (minutes < 60 * 5) return "a few evenings";
  if (minutes < 60 * 15) return "a few weeks";
  if (minutes < 60 * 40) return "a month or two";
  return "a season or more";
}

/** An aim that may suit the reader, and why. */
export interface Offer {
  id: string;
  title: string;
  question: string;
  minutes: number;
  /** Readings on the way, and how many of them the reader seems to have. */
  all: number;
  had: number;
  /** The subjects it goes through, by their places, in order. */
  trees: number[];
  /** What it has to do with what they know from elsewhere, as HTML. */
  because?: string;
}
export function offer(d: NextData, b: Belief, log: Logged[], s: Said, id: string): Offer | null {
  const to = aim(d, id);
  if (!to) return null;
  const walk = [...wayTo(d, id)];
  const has = walked(d, b, log, "straight");
  const left = walk.filter((i) => !has(i));
  const entries = (endingTo(d, id)?.last ?? []).filter((e) => !metEntry(s, e));
  const seen = stops(d, id).flatMap((x) => x.read);
  const idea = d.ideas.find((x) => `idea:${x.id}` === id);
  return {
    ...to,
    minutes: [...left.map((i) => d.readings[i]), ...entries].reduce((sum, x) => sum + x.minutes, 0),
    all: walk.length,
    had: walk.length - left.length,
    trees: [...new Set((idea ? seen : walk.sort((x, y) => x - y)).map((i) => d.readings[i].tree))],
    because: s.grounds.map((g) => idea?.for[g]).find((x) => x),
  };
}
export const aims = (d: NextData) => [...d.ideas.map((x) => `idea:${x.id}`), ...d.inquiries.map((q) => q.id), ...d.subjects.map((t) => `subject:${t.id}`)];

/**
 * Four aims that differ: one that is near, two ideas that begin in what the reader knows, and one farther away. What
 * they chose to study and what they worked on lately counts, and so does what they know from elsewhere.
 */
export function suggest(d: NextData, b: Belief, log: Logged[], s: Said): Offer[] {
  const own = byReading(d, log);
  const lately = new Set(d.readings.flatMap((r, i) => (own[i].length ? [r.tree] : [])));
  const known = d.subjects.map((_, k) => {
    const l = d.readings.flatMap((r, i) => (r.tree === k ? [b.held[i]] : []));
    return l.reduce((x, y) => x + y, 0) / l.length;
  });
  const all = aims(d).flatMap((id) => offer(d, b, log, s, id) ?? []).filter((o) => o.minutes > 0 && o.id !== s.goal);
  const likes = (o: Offer) => {
    const wanted = o.trees.filter((k) => s.focus.includes(d.subjects[k].id)).length;
    return 1 + 3 * Math.min(2, wanted) / (s.focus.length ? 1 : 2) + (o.because ? 1.5 : 0) + 0.5 * o.trees.filter((k) => lately.has(k)).length / o.trees.length + Math.max(...o.trees.map((k) => known[k]));
  };
  const out: Offer[] = [];
  const take = (l: Offer[], worth: (o: Offer) => number) => {
    // Not twice from the same subject, if there is another.
    const free = l.filter((o) => !out.includes(o)).map((o) => ({ o, w: worth(o) * (out.some((x) => x.trees.at(-1) === o.trees.at(-1)) ? 0.6 : 1) }));
    if (free.length) out.push(free.reduce((a, x) => (x.w > a.w ? x : a)).o);
  };
  const [ideas, questions] = [all.filter((o) => o.id.startsWith("idea:")), all.filter((o) => !o.id.includes(":"))];
  // One that a few evenings are enough for, and for which most is there.
  take(questions.filter((o) => o.minutes < 60 * 5), (o) => likes(o) * (0.5 + o.had / o.all));
  take(ideas, (o) => likes(o) * (0.5 + o.had / o.all));
  take(ideas, (o) => likes(o) * (0.5 + o.had / o.all));
  take(questions.filter((o) => o.minutes >= 60 * 5), (o) => likes(o) * (0.5 + o.had / o.all));
  return out;
}
