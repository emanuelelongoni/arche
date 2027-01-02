// The larger texts on the way: inquiries in chapters, treatises, the pages of a subject, arcs and the turns of the atlas.
// They have no questions with an answer, so they never show that somebody has a reading, and no way depends on them.
// What this file decides is the moment: when somebody can follow one, and when it gives most. docs/proposals/next/levels.md says why.
import { active, paused, readAt, readingOf, type NextData, type Said } from "./next.ts";
import type { Logged } from "./drilled.ts";
import { goalsOf } from "./goals.ts";
import { EVERYTHING, wayOf, wayTo, type Way } from "./way.ts";

export type Level = "inquiry" | "treatise" | "subject" | "arc" | "atlas";
export interface Work {
  /** `treatise:roots`. Under this name it is set aside. */
  id: string;
  /** A step of a journey can also be an entry of the library, or the front page of an inquiry. */
  level: Level | "step";
  /** Without the number of a chapter, if it has chapters. */
  href: string;
  title: string;
  question: string;
  /** Each a sitting. */
  chapters: number;
  /** Of one chapter. */
  minutes: number;
  /** The readings of each inquiry that it gathers, as far as they are in the plan of `/next`. */
  of: number[][];
  /** What one must have, and before which chapter, counted from 0. What only one place in it uses is `light`. Null: nobody has said. */
  needs: { of: number; from: number; light?: boolean }[] | null;
}
/** A step of a journey made at `/way` that is no reading. */
export interface Step {
  /** Under this name `/way` marks it as done. */
  id: string;
  href: string;
  title: string;
  question: string;
  minutes: number;
}
export interface Place {
  work: Work;
  /** The chapter, counted from 0. */
  chapter: number;
  why: "way" | "aim" | "begun" | "opens" | "gathers" | "whole" | "joins";
}

/** Why now, for the reader. */
const WHY: Record<Place["why"], string> = {
  way: "This comes next on your journey.",
  aim: "This is the question that you want to answer.",
  begun: "You have begun this, and it goes on here.",
  opens: "You can begin with this now. It asks what your next readings answer piece by piece.",
  gathers: "It uses things that you have met and shows where they lead.",
  whole: "The subject as a whole, and how it came about.",
  joins: "One idea that runs through several subjects in which you have been.",
};
/** The reason and the time, in a sentence or two. The time of an entry is not known. */
export const whyOf = ({ work, chapter, why }: Place) =>
  WHY[why] + (work.minutes ? ` About ${work.minutes} minutes${work.chapters > 1 ? `, chapter ${chapter + 1} of ${work.chapters}` : ""}.` : "");
export const hrefOf = ({ work, chapter }: Place) => (work.chapters > 1 ? `${work.href}/${chapter + 1}` : work.href);

/** So many readings lie at least between two larger texts, on each way. An inquiry that is an aim waits for nothing. */
export const APART: Record<Way, number> = { straight: 12, views: 8, ground: 4 };
/** So many chapters in a row, and as many readings before the next. */
export const CHAPTERS = 3;

/** The name under which a chapter, or a text without chapters, is marked as read: the same as at `/way`, so that a mark made on either page holds on both. */
export const chapterOf = (w: Work, k: number) => (w.level === "step" ? w.id : `page:${w.chapters > 1 ? `${w.href}/${k + 1}` : w.href}`);
/** A step of a journey as a text whose turn it is. */
export const placeOf = (x: Step): Place => ({ work: { ...x, level: "step", chapters: 1, of: [], needs: null }, chapter: 0, why: "way" });
const done = (s: Said, w: Work, k: number) => !!s.says[chapterOf(w, k)]?.has;
/** The first chapter that was not read, or null after the last. */
export const nextChapter = (s: Said, w: Work): number | null => {
  for (let k = 0; k < w.chapters; k++) if (!done(s, w, k)) return k;
  return null;
};
const begun = (s: Said, w: Work) => nextChapter(s, w) !== 0;
/** What is still missing before one can follow it up to a chapter. */
export const lacking = (w: Work, k: number, has: (i: number) => boolean) => (w.needs ?? []).filter((n) => !n.light && n.from <= k && !has(n.of)).map((n) => n.of);

/** Whether an inquiry is behind the reader: its main line. What stands beside it is not on every way. */
const had = (d: NextData, q: number[], has: (i: number) => boolean) => {
  const spine = q.filter((i) => d.readings[i].role === "spine");
  return (spine.length ? spine : q).every(has);
};

/** Every larger text that can be followed now and has to do with what the reader wants, the best first. */
export function open(d: NextData, has: (i: number) => boolean, s: Said, now: number): Place[] {
  const goals = active(s);
  const way = goals.length ? new Set(goals.flatMap((g) => [...wayTo(d, g)])) : null;
  const wanted = (i: number) => (way ? way.has(i) : !s.focus.length || goalsOf(s).includes(EVERYTHING) || s.focus.includes(d.subjects[d.readings[i].tree].id));
  const every = [...new Set(d.readings.map((r) => r.inquiry))].map((q) => d.readings.flatMap((r, i) => (r.inquiry === q ? [i] : [])));
  const places = (d.works ?? []).flatMap((w): (Place & { worth: number })[] => {
    const chapter = nextChapter(s, w);
    if (chapter === null || !w.needs || (s.later[w.id] ?? 0) > now || lacking(w, chapter, has).length) return [];
    const aim = w.level === "inquiry" && goals.includes(w.id.slice(8));
    // Whoever only passes by begins with what they can finish.
    if (!aim && !begun(s, w) && lacking(w, w.chapters, has).length) return [];
    const at = (why: Place["why"], worth: number) => [{ work: w, chapter, why, worth }];
    if (aim) return at("aim", 5);
    if (begun(s, w)) return at("begun", 4);
    const all = w.of.flat();
    // Some treatises are about inquiries that have no readings yet. What they need says to whom they matter.
    const about = all.length ? all : w.needs.map((n) => n.of);
    const near = about.length ? about.filter(wanted).length / about.length : way || s.focus.length ? 0 : 0.5;
    if (!near && w.level !== "arc" && w.level !== "atlas") return [];
    // An arc or a turn whose inquiries are mostly not written yet still speaks to whoever has been in several subjects.
    const few = w.level === "arc" ? w.of.length < 2 : w.level === "atlas" && w.of.length < 3;
    const whole = (few ? every : w.of).filter((q) => q.length && had(d, q, has));
    const trees = new Set(whole.map((q) => d.readings[q[0]].tree));
    switch (w.level) {
      case "inquiry":
        // Its own question comes before its readings, not after them.
        return !all.length || all.some(has) ? [] : at("opens", 1 + near);
      case "subject":
        return all.some(has) ? at("whole", 3) : [];
      case "treatise":
        // It tells anew what one has met, or carries it on.
        return whole.length || (!all.length && about.some(has)) ? at("gathers", 2 + near) : [];
      case "arc":
        return trees.size >= 2 ? at("joins", 2 + trees.size / 4) : [];
      case "step":
        return [];
      case "atlas":
        return whole.length >= 3 && trees.size >= 2 ? at("joins", 2 + trees.size / 4) : [];
    }
  });
  return places.sort((x, y) => y.worth - x.worth || (x.work.id < y.work.id ? -1 : 1)).map(({ work, chapter, why }) => ({ work, chapter, why }));
}

/**
 * The larger text whose turn it is, or null. One at a time. `next` is the reading that would come otherwise: a new text
 * begins only where an inquiry is behind the reader, and the one that opens an inquiry only right before its first reading.
 */
export function larger(d: NextData, has: (i: number) => boolean, log: Logged[], s: Said, now: number, next: number | null): Place | null {
  if (!d.works?.length || paused(s)) return null;
  const all = open(d, has, s, now);
  if (!all.length) return null;
  const own = new Map(d.works.flatMap((w) => Array.from({ length: w.chapters }, (_, k) => [chapterOf(w, k), w] as const)));
  /** Readings and chapters in the order in which they were read; a chapter stands as its text. */
  const past = [...readAt(d, log, s), ...Object.entries(s.says).flatMap(([id, x]): [Work, number][] => (x.has && own.has(id) ? [[own.get(id)!, x.at]] : []))].sort((x, y) => x[1] - y[1]).map(([x]) => x);
  const last = past.findLastIndex((x) => typeof x !== "number");
  const since = past.length - 1 - last;
  const under = all.find((p) => p.why === "aim") ?? all.find((p) => p.why === "begun");
  if (under) {
    // Its chapters belong together, but the way goes on beside them.
    const before = past.slice(0, last + 1);
    const row = last - before.findLastIndex((x) => x !== under.work);
    return next === null || last < 0 || past[last] !== under.work || (since ? since >= CHAPTERS : row < CHAPTERS) ? under : null;
  }
  // Whoever wants one question answered is not held up by others.
  if (wayOf(s.way) === "straight" && active(s).length && active(s).every((g) => d.inquiries.some((q) => q.id === g))) return null;
  // At the end of the way nothing new begins that only stands near it.
  if (next === null) return all.find((p) => p.why !== "opens") ?? null;
  if (last >= 0 && since < APART[wayOf(s.way)]) return null;
  const before = past.findLast((x) => typeof x === "number");
  const between = before === undefined || d.readings[before].inquiry !== d.readings[next].inquiry;
  if (!between) return null;
  return all.find((p) => p.why !== "opens" || p.work.id === `inquiry:${d.readings[next].inquiry}`) ?? null;
}

/** The inquiry whose long text was finished and whose readings nobody has asked about since, if the reader seems to lack any: some answers may spare them these. */
export function justRead(d: NextData, has: (i: number) => boolean, log: Logged[], s: Said): string | null {
  for (const w of d.works ?? []) {
    if (w.level !== "inquiry" || !w.of.length || nextChapter(s, w) !== null || had(d, w.of[0], has)) continue;
    const at = Math.max(...Array.from({ length: w.chapters }, (_, k) => s.says[chapterOf(w, k)].at));
    if (!log.some((l) => l.by === "next" && l.at > at && w.of[0].includes(readingOf(d, l.drill)))) return w.id;
  }
  return null;
}
