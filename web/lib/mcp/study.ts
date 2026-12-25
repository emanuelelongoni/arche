// What one reader has done, told to their assistant, and what they want to keep from a conversation.
import { inWords, isRead } from "../handwriting/lines";
import { nextData } from "../next";
import { isWorth, VERSION } from "../study/backup";
import { joinDone } from "../study/done";
import { beliefOf, choose, due, type Said } from "../study/next";
import type { Paper } from "../study/store";
import { SITE } from "./tell";

const NOTHING: Said = { v: 1, from: null, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {} };
const day = (at: number) => new Date(at).toISOString().slice(0, 10);
const cut = (s: string, n: number) => (s.length > n ? `${s.slice(0, n)}…` : s);

/** A reading counts as had, or as not, only when there is little doubt; the rest is left out. */
const SURE = 0.8;

export function told(papers: Paper[], now: number): string {
  const { kept, said: words } = joinDone({ kept: { v: 1, piles: {}, met: {}, log: [] }, said: null }, papers, VERSION);
  const said = words ?? NOTHING;
  const d = nextData();
  const parts: string[] = [];
  if (kept.log.length || said.began) {
    const b = beliefOf(d, kept.log, said);
    const name = (i: number) => `- ${d.readings[i].plain} ${SITE}${d.readings[i].href}`;
    const list = (title: string, l: number[]) => (l.length ? parts.push(`${title}\n${l.map(name).join("\n")}`) : 0);
    list("What the page /next proposes now, the first before the others:", choose(d, b, kept.log, said, now));
    list("To be asked about again, because some time has passed:", due(d, b, kept.log, now).slice(0, 8));
    list("What they seem to have. An estimate from few answers, not a mark:", b.held.flatMap((p, i) => (p >= SURE ? [i] : [])));
    const missed = kept.log.filter((l) => l.result === "wrong").slice(-10);
    if (missed.length) parts.push(`Exercises with a wrong answer, the latest last:\n${missed.map((l) => `- ${l.drill}, ${day(l.at)}`).join("\n")}`);
  } else parts.push("They have not answered any questions on Archē yet, so nothing is known about what they have.");

  const written = papers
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
