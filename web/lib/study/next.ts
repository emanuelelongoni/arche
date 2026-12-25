// What this browser knows about the reader for the page `/next`, and what follows from it. The answers are in the
// log of the drills (drilled.ts), so that everything a reader answers anywhere counts; here is only what they said.
import { drilled, saidAt, toldKept, type Logged } from "./drilled.ts";
import { believe, comeBack, DAY, FEWEST, proposals, type Answer, type Belief, type Evidence } from "./known.ts";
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
  /** How many readings stand on it. */
  opens: number;
  questions: { id: string; guess: number; needs: string[] }[];
  at: [number, number];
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
}
export interface NextData {
  readings: NextReading[];
  further: Further[];
  inquiries: { id: string; title: string }[];
  /** The place of the reading to which a drill or a family of drills belongs. */
  owner: Record<string, number>;
  /** The same for everything asked by a page: a written reading, or a statement. */
  devs: Record<string, number>;
  background: { id: string; title: string }[];
}

/** What the belief about a reader needs, without what `/next` shows: for other pages, at `/next/known`. */
export interface Placing {
  readings: Pick<NextReading, "id" | "needs" | "questions">[];
  owner: Record<string, number>;
  devs: Record<string, number>;
}

export interface Said {
  v: 1;
  /** How far they say they have come, from 0 to 1; null before they were asked. */
  from: number | null;
  /** What they say they do not know, of what a question may ask for. */
  lacks: string[];
  /** When the placement began and ended. */
  began: number | null;
  ended: number | null;
  /** What they corrected. */
  says: Record<string, { has: boolean; at: number }>;
  /** Set aside until then. */
  later: Record<string, number>;
  /** The inquiry they want to reach. */
  goal: string | null;
  /** When each of the fields above was last changed, in milliseconds, so that two devices can be joined. */
  set: Partial<Record<Field, number>>;
}
type Field = Exclude<keyof Said, "v" | "set">;
const nothing = (): Said => ({ v: 1, from: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, set: {} });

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
  try {
    localStorage.setItem(saidAt(), JSON.stringify(s));
    toldKept();
  } catch {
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

export function evidence(d: Placing, log: Logged[], s: Said): Evidence[] {
  const out: Evidence[] = [];
  d.readings.forEach((r, of) => {
    const own = log.filter((l) => readingOf(d, l.drill) === of);
    const last = new Map(own.map((l) => [`${l.drill}#${l.case ?? ""}`, l]));
    const kept = [...last.values()].sort((a, b) => b.at - a.at);
    const says = s.says[r.id];
    for (const l of kept.slice(0, LATEST)) {
      // What they say about themselves replaces the answers before it.
      if (says && l.at < says.at) continue;
      const q = r.questions.find((x) => x.id === l.drill);
      out.push({ of, answer: ANSWER[l.result], guess: q?.guess ?? 0.25, weight: l.by === "next" ? 1 : ON_ITS_PAGE });
    }
    if (says) out.push({ of, answer: says.has ? "right" : "unsure", guess: 0.12 });
  });
  return out;
}

export const beliefOf = (d: Placing, log: Logged[], s: Said): Belief => believe(d.readings, s.from ?? 0, evidence(d, log, s));

/** The readings on the way to an inquiry, itself included. */
export function wayTo(d: NextData, goal: string): Set<number> {
  const way = new Set<number>();
  const add = (i: number) => {
    if (way.has(i)) return;
    way.add(i);
    d.readings[i].needs.forEach(add);
  };
  d.readings.forEach((r, i) => r.inquiry === goal && add(i));
  return way;
}

/** What to read next: the first, and at most two others, from other inquiries where there are any. */
export function choose(d: NextData, b: Belief, log: Logged[], s: Said, now: number): number[] {
  const way = s.goal ? wayTo(d, s.goal) : null;
  const latest = log.length ? readingOf(d, log[log.length - 1].drill) : -1;
  const begun = latest < 0 ? null : d.readings[latest].inquiry;
  const worth = d.readings.map((r, i) => (1 + 0.15 * Math.log2(1 + r.opens)) * (r.role === "spine" ? 1 : 0.75) * (r.inquiry === begun ? 1.15 : 1) * (way?.has(i) ? 6 : 1));
  const not = new Set(d.readings.flatMap((r, i) => ((s.later[r.id] ?? 0) > now ? [i] : [])));
  const [first, ...rest] = proposals(b, { worth, not });
  if (first === undefined) return [];
  const out = [first];
  for (const i of [...rest.filter((i) => d.readings[i].inquiry !== d.readings[first].inquiry), ...rest])
    if (out.length < 3 && !out.includes(i) && (out.length < 2 || d.readings[i].inquiry !== d.readings[out[1]].inquiry || rest.length < 3)) out.push(i);
  return out;
}

/** So much must speak for a reading before something is built on it that is not on the way through the plan. */
const FIRM = 0.7;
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
  return assessed || (e.length >= 8 && new Set(e.map((x) => x.of)).size >= 4) ? believe(d.readings, s.from ?? 0, e, many) : null;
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
 * One step deeper, or into another subject: from readings the reader firmly has, rather from those they were at
 * lately or that lie on the way to their aim. Among equals the day decides, so that all of them have their turn.
 */
export function further(d: NextData, b: Belief, log: Logged[], s: Said, now: number, kind: Further["kind"]): Further | null {
  const way = s.goal ? wayTo(d, s.goal) : null;
  const lately = new Set(log.slice(-12).filter((l) => l.result !== "wrong").map((l) => readingOf(d, l.drill)));
  const day = Math.floor((now - new Date(now).getTimezoneOffset() * 60_000) / DAY);
  let best: Further | null = null;
  let most = 0;
  for (const f of d.further) {
    if (f.kind !== kind || s.says[f.id]?.has || (s.later[f.id] ?? 0) > now || f.needs.some((n) => s.lacks.includes(n))) continue;
    const firm = Math.min(...f.from.map((i) => b.held[i]));
    if (firm < FIRM) continue;
    const worth = firm * (f.from.some((i) => lately.has(i)) ? 1.3 : 1) * (way && f.from.some((i) => way.has(i)) ? 1.3 : 1) * (0.6 + 0.8 * lot(f.id, day));
    if (worth > most) [best, most] = [f, worth];
  }
  return best;
}

/** Readings to be asked about again, the longest overdue first. */
export function due(d: NextData, b: Belief, log: Logged[], now: number): number[] {
  return d.readings
    .map((_, i) => ({ i, at: comeBack(log.filter((l) => readingOf(d, l.drill) === i).map((l) => ({ answer: ANSWER[l.result], at: l.at }))) }))
    // What was never there does not come back; it is read.
    .filter((x) => x.at !== null && x.at <= now && b.held[x.i] >= 0.4)
    .sort((x, y) => x.at! - y.at!)
    .map((x) => x.i);
}

/** The question of a reading that was not asked for the longest time, among those the reader can understand. */
export function questionFor(d: NextData, of: number, log: Logged[], s: Said, since = Infinity): string | null {
  const when = (id: string) => log.findLast((l) => l.drill === id)?.at ?? 0;
  const can = d.readings[of].questions.filter((q) => !q.needs.some((n) => s.lacks.includes(n)) && when(q.id) < since);
  return can.length ? can.reduce((a, q) => (when(q.id) < when(a.id) ? q : a)).id : null;
}
export const answers = () => drilled().log;
