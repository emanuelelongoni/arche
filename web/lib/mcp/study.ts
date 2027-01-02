// What one reader has done, told to their assistant, and what they want to keep from a conversation.
import { inWords, isRead } from "../handwriting/lines";
import { endingOf } from "../ending";
import { nextData } from "../next";
import { isWorth, VERSION } from "../study/backup";
import { joinDone } from "../study/done";
import { DAY } from "../study/known";
import { beliefOf, choose, due, rests, type Said } from "../study/next";
import { goalsOf } from "../study/goals";
import { pathOf } from "../study/path";
import type { Review } from "../study/review";
import type { Paper } from "../study/store";
import { endingTo } from "../study/way";
import { SITE } from "./tell";

const NOTHING: Said = { v: 1, from: null, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {} };
const day = (at: number) => new Date(at).toISOString().slice(0, 10);
const plain = (html: string) => html.replace(/<[^>]*>/g, "").replaceAll("&amp;", "&");
const cut = (s: string, n: number) => (s.length > n ? `${s.slice(0, n)}…` : s);

/** A reading counts as had, or as not, only when there is little doubt; the rest is left out. */
const SURE = 0.8;

/** A review that a reader asked for. */
export type Reviewed = Pick<Review, "remarks" | "outcome"> & { exercise: string; asked: number };
const OUTCOME: Record<Review["outcome"], string> = { none: "no fault found, which does not mean that it is right", gap: "something is missing", error: "something is wrong", unsure: "could not be judged" };
/** Days for which it is said when something comes back, for whoever plans ahead. */
const AHEAD = 21;
/** So many readings of the way to an aim are named. */
const WAY = 12;

export function told(papers: Paper[], now: number, reviews: Reviewed[] = []): string {
  const { kept, said: words } = joinDone({ kept: { v: 1, piles: {}, met: {}, log: [] }, said: null }, papers, VERSION);
  const said = words ?? NOTHING;
  const d = nextData();
  const goals = goalsOf(said);
  for (const g of goals) {
    const end = g.startsWith("atom:") ? endingOf(g.slice(5)) : null;
    if (end) d.endings = { ...d.endings, [end.id]: end, [g.slice(5)]: end };
  }
  const parts: string[] = [];
  if (kept.log.length || said.began) {
    const b = beliefOf(d, kept.log, said, now);
    const name = (i: number) => `- ${d.readings[i].plain} (about ${d.readings[i].minutes} minutes) ${SITE}${d.readings[i].href}`;
    const last = kept.log.at(-1);
    if (last) parts.push(`They last answered an exercise at ${new Date(last.at).toISOString().slice(0, 16)} UTC. It is now ${new Date(now).toISOString().slice(0, 16)} UTC.`);
    const list = (title: string, l: number[]) => (l.length ? parts.push(`${title}\n${l.map(name).join("\n")}`) : 0);
    list("What the page /next proposes now, the first before the others:", choose(d, b, kept.log, said, now));
    const rest = goals.filter((g) => said.rest?.includes(g));
    if (goals.length > 1) parts.push(`They have ${goals.length} aims at once${said.turns === "one" ? " and study them one after the other" : ""}. What several of them need is counted for each.`);
    for (const goal of goals) {
      const path = pathOf(d, b, kept.log, said, now, 30, goal);
      if (!path || path.reached) continue;
      const ending = endingTo(d, goal);
      const left = path.stations.flatMap((s) => s.read.flatMap((r) => (r.has ? [] : [r.of])));
      const entries = path.last.filter((e) => !e.has);
      const reading = entries.reduce((n, e) => n + e.minutes, 0);
      const name = d.readings.find((r) => `read:${r.id}` === goal)?.plain ?? ending?.plain ?? plain(path.goal.title);
      list(`${goals.length > 1 ? "One of their aims" : "Their aim"} is “${name}”${rest.includes(goal) ? ", which rests for now" : ""}. They seem to have ${path.had} of the ${path.all} readings on the way, and the others take about ${path.minutes - reading} minutes. The next of them, in order:`, left.slice(0, WAY));
      if (entries.length) parts.push(`${left.length ? "After these readings" : `On the way to their aim, “${name}”, only`} entries of the library are left, about ${reading} minutes, in order:\n${entries.slice(0, WAY).map((e) => `- ${e.plain} (${e.kind}) ${SITE}${e.href}`).join("\n")}`);
    }
    list(`To be asked about again now, at ${SITE}/next:`, due(d, b, kept.log, now).slice(0, 8));
    const soon = rests(d, kept.log).flatMap((r, i) => (r && r.due > now && r.due < now + AHEAD * DAY && b.held[i] >= 0.4 ? [{ i, at: r.due }] : []));
    if (soon.length) parts.push(`To be asked about again later, at ${SITE}/next:\n${soon.sort((x, y) => x.at - y.at).map(({ i, at }) => `- ${day(at)}: ${d.readings[i].plain}`).join("\n")}`);
    const had = d.readings.filter((_, i) => b.held[i] >= SURE);
    if (had.length) parts.push(`What they seem to have. An estimate from few answers, not a mark:\n${had.map((r) => `- ${r.plain} ${SITE}${r.href}`).join("\n")}`);
    const missed = kept.log.filter((l) => l.result === "wrong").slice(-10);
    if (missed.length) parts.push(`Exercises with a wrong answer, the latest last:\n${missed.map((l) => `- ${l.drill}, ${day(l.at)}`).join("\n")}`);
  } else parts.push("They have not answered any questions on Archē yet, so nothing is known about what they have.");

  const objected = reviews.filter((r) => r.outcome !== "none" || r.remarks.length);
  if (objected.length)
    parts.push(
      `What reviews by a language model said about their answers, the latest first. A review can be wrong:\n${objected
        .slice(0, 10)
        .map((r) => `- ${r.exercise}, ${day(r.asked)}: ${OUTCOME[r.outcome]}${r.remarks.map((m) => `\n  - ${m.kind}, at “${cut(m.quote, 200)}”: ${cut(m.text || `should be “${m.fix ?? ""}”`, 400)}`).join("")}`)
        .join("\n")}`,
    );

  const written = papers
    // Comments and highlights on a page are the reader's alone, on words or drawn beside them.
    .map((p) => ({ ...p, things: p.things.filter((t) => t.type !== "mark"), strokes: p.strokes.filter((s) => s.tool !== "marker") }))
    .filter((p) => !p.id.startsWith("done:") && isWorth(p))
    .sort((x, y) => y.changed - x.changed)
    .slice(0, 12)
    .map((p) => {
      const texts = [p.answer && inWords(p.answer), ...p.things.map((t) => (t.type === "text" ? t.source : ""))].filter((t) => t?.trim()) as string[];
      const hand = p.strokes.length || (p.answer?.hand?.strokes.length && !(p.answer.hand.read?.checked && isRead(p.answer.hand))) ? "There is handwriting, which cannot be read here." : "";
      return `## ${p.title} (${p.id}), ${day(p.changed)}\n${[...texts.map((t) => cut(t.trim(), 1500)), hand].filter(Boolean).join("\n\n")}`;
    });
  if (written.length) parts.push(`What they wrote last, in their own words:\n\n${written.join("\n\n")}`);
  return parts.join("\n\n");
}

/** A note as a whiteboard of the desk, which says where it comes from. */
export function note(title: string, text: string, now: number): Paper {
  const id = Array.from(crypto.getRandomValues(new Uint8Array(9)), (b) => (b % 36).toString(36)).join("");
  const source = `${text.trim()}\n\n(From a conversation with an assistant, ${day(now)}. Nobody at Archē has checked it.)`;
  return { v: VERSION, id: `board:${id}`, title: title.trim(), strokes: [], things: [{ id: `${id}t`, at: "", x: 80, y: 80, type: "text", source, hand: null }], made: now, changed: now };
}
