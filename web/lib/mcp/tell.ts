// The library in plain text, for an assistant and not for a page: Markdown with LaTeX, and names with their ids.
import { begin, failure } from "../diagnostics/probe";
import { developments, shownIn } from "../developments";
import { pileAsWritten } from "../drills";
import { formOf, withNotes, type Item } from "../form";
import { gathered } from "../inquiries";
import { GROUPS, pageAsWritten, type RawEntry } from "../pages";
import { exercise, ownFromMemory } from "../review/exercise";
import { fixed } from "../review/fixed";
import { once } from "../once";
import { atomTitle, isUntitled } from "../render";
import { hasAtom, incoming, KIND, kindName, loadAtom, type Atom } from "../repo";
import { answer } from "../search/search";
import { onSite } from "../subjectKeys";
import { acrossSubjects, isSentence, occurrences } from "../techniques";

export const SITE = "https://www.arche.academy";
const DRAFT = "Status: draft. The owner of Archē has not accepted it yet.";

/** Links that lead out of a conversation too. */
const afar = (s: string) => s.replace(/\[([^\]]*)\]\(\/read\/([\w.-]+)[^)]*\)/g, (whole, words: string, id: string) => (onSite(id) ? whole : words)).replace(/\]\(\/(?=[a-z])/g, `](${SITE}/`);
const REF = /\[\[([\w.-]+)(?:\|([^\]]+))?\]\]/g;
/** What an atom is called: its title, or its first words. */
export function nameOf(id: string): string {
  const title = atomTitle(id);
  if (title !== id) return title.replace(REF, (_, i: string, w?: string) => w ?? atomTitle(i));
  const text = (loadAtom(id)?.body ?? "").replace(/\s+/g, " ").trim();
  return text.length > 140 ? `${text.slice(0, 140)}…` : text || id;
}
const plain = (s: string) => once(s, (id) => (hasAtom(id) && !isUntitled(id) ? atomTitle(id) : null)).replace(REF, (_, id: string, w?: string) => `${w ?? nameOf(id)} (${id})`).trim();
const addressOf = (id: string) => (developments().has(id) || gathered().has(id) ? `${SITE}/read/${id}` : `${SITE}/atom/${id}`);
const line = (id: string, why = "") => `- ${kindName(loadAtom(id)?.kind ?? "reading")}: ${nameOf(id)} (${id})${why ? `. ${plain(why)}` : ""}`;

const READINGS = ["reading", "reading to come"];
/** What the other tools can open: atoms and readings, without the solutions, which nobody asked for. */
const ALL = new Set([...READINGS, ...Object.keys(KIND).filter((k) => k !== "solution")]);

export async function find(asked: string, kind: string | undefined, most: number): Promise<string> {
  const { hits } = await answer(asked, { most, kinds: !kind ? ALL : new Set(kind === "reading" ? READINGS : [kind]) });
  // Resolving the hits can itself load the library. Keep this separate from search.
  const end = begin("lookup");
  try {
    if (!hits.length) {
      end?.("empty");
      return `Nothing in the library answers to "${asked}". That may mean that Archē does not have it yet.`;
    }
    const text = hits
      .map(({ doc: { id } }) => {
        const d = developments().get(id) ?? gathered().get(id);
        return d ? `- Reading: ${plain(d.title)} (${id}) ${addressOf(id)}` : `${line(id)} ${addressOf(id)}`;
      })
      .join("\n");
    end?.("ok");
    return text;
  } catch (e) {
    end?.(failure(e));
    throw e;
  }
}

const leanOf = (a: Atom) =>
  a.lean?.declaration
    ? `Lean: ${a.lean.declaration}${a.lean.status ? `, ${a.lean.status}` : ""}${a.lean.scope ? `. Scope: ${plain(String(a.lean.scope))}` : ""}`
    : "Lean: no certificate is recorded.";

/** How to come by the answer to what stands here. */
const HELP = (id: string) => `Before you help with it, call answer_key with ${id}.`;
const YOURS = "(Here the page shows the reader's own answer again";

/** A reading for somebody who does not see the page: all its words, with what the page folds away marked as such, and without the answers to its exercises. */
function reading(source: string, page: string, lists: { techniques?: string; neighbours?: string } = {}): string {
  const { items, notes } = formOf(source);
  const pictures = (t: string) => t.replace(/^!\[[^\]]*\]\s*$/gm, "(A picture stands here on the page.)");
  const words = (t: string) => pictures(withNotes(t, notes, (note, phrase) => `(Note in the margin${phrase ? `, at “${phrase}”` : ""}: ${pictures(note).trim()})`)).trim();
  const title = (i: Item) => (i.type === "write" ? i.title || i.name : "");
  const say = (i: Item): string => {
    switch (i.type) {
      case "prose":
        return words(i.text);
      case "told":
        return `**${i.title || nameOf(i.id)}** (${i.id})\n${words(i.text)}`;
      case "claim":
        return `**${i.title}**\n${words(i.text)}${i.proof.trim() ? `\n\nProof, folded away on the page: ${words(i.proof)}` : ""}`;
      case "pause":
        return `QUESTION TO STOP AT${i.yes === undefined ? "" : `, of yes or no (the right answer is ${i.yes ? "yes" : "no"})`}: ${words(i.text)}${i.answer.trim() ? `\n(Folded away on the page until the reader opens it: ${words(i.answer)})` : ""}`;
      case "note":
        return `Note in the margin: ${pictures(i.text).trim()}`;
      case "aloud":
        return `How it is said out loud:\n${i.text.trim()}`;
      case "write": {
        const has = [i.hints.length && "hints", i.answers.some((t) => t.trim()) && "a good answer"].filter(Boolean).join(" and ");
        return `EXERCISE ${page}/${i.name}, to be answered in writing${i.title ? ` (${i.title})` : ""}:\n${words(i.text)}${has ? `\n(The library has ${has}. ${HELP(`${page}/${i.name}`)})` : ""}`;
      }
      case "recall": {
        const to = items.map((x) => (x.type === "write" && x.name === i.name ? title(x) : "")).find(Boolean);
        return `${YOURS}${to ? `, to “${to}”` : ""}.)\n${words(i.text)}`;
      }
      case "said":
        return `${words(i.text)}\n(On the page the reader can change the numbers in this.)`;
      case "figure":
        return `(A picture stands here on the page.${i.text.trim() ? ` Below it: ${words(i.text)}` : ""})`;
      case "live":
        return "(Something to try with one's own hands stands here on the page.)";
      case "bench":
        return `(A proof of ${i.atom} stands here on the page, line by line, and the reader can take one of its conditions away.)`;
      case "worlds":
        return `(The ${i.proof ? "proof" : "statement"} stands here on the page in several settings.)`;
      case "proofs":
        return "(A map of proofs stands here on the page.)";
      case "neighbours":
      case "techniques":
        return lists[i.type] ?? "";
      case "check":
        return `(An exercise with a fixed answer stands here on the page. ${HELP(`${page}.${i.name}`)})`;
      case "drills": {
        const pile = pileAsWritten(`${page}#${i.name}`);
        return pile ? `(EXERCISES with fixed answers stand here on the page: ${pile.title}. Before you help with one, call answer_key with ${page}#${i.name}. It gives the questions and their answers.${pile.note ? ` In the margin beside them: ${pictures(pile.note).trim()}` : ""})` : "";
      }
      case "atom":
      case "problem": {
        const a = loadAtom(i.id);
        return a ? `${kindName(a.kind)} (${i.id}): ${a.body.trim()}${a.kind === "problem" && incoming(i.id).solutions.length ? `\n(The library has a solution. ${HELP(i.id)})` : ""}` : "";
      }
      case "unknown":
        return "";
    }
  };
  return afar(items.map(say).filter(Boolean).join("\n\n").replace(/\n{3,}/g, "\n\n"));
}

/** The page that teaches an atom, where it has one. */
function teaching(id: string): string {
  const page = pageAsWritten(id);
  if (!page) return "";
  const { front, source } = page;
  const entry = ({ atom, name, says, how, more }: RawEntry) => `- ${name}${atom ? ` (${atom})` : ""}: ${[says, how && `(In what sense it is the same: ${how}.)`, more && `More about it: ${more}`].filter(Boolean).join(" ")}`;
  const neighbours = (Object.keys(GROUPS) as (keyof typeof GROUPS)[]).flatMap((k) => {
    const g = front.neighbours?.[k];
    return g ? [[`${GROUPS[k]}:`, ...(g.note ? [g.note.replace(/^!\[[^\]]*\]\s*$/gm, "").trim()] : []), ...g.items.filter((i) => !i.atom || onSite(i.atom)).map(entry)].join("\n")] : [];
  });
  const lists = {
    techniques: front.techniques?.length ? front.techniques.map(entry).join("\n") : "",
    neighbours: neighbours.join("\n\n"),
  };
  const around = Array.isArray(front.reading) ? front.reading : front.reading ? [{ id: front.reading, says: "" }] : [];
  const readings = around.flatMap(({ id: r, says }) => {
    const d = developments().get(r);
    return d ? [`- ${d.title} (${r}) ${addressOf(r)}${says ? ` ${says}` : ""}`] : [];
  });
  return afar([
    "## Its page on the site, which teaches it",
    front.says ? `In plain words: ${front.says.trim()}` : "",
    front.needs ? `What it takes for granted: ${front.needs.trim()}` : "",
    readings.length ? `${Array.isArray(front.reading) ? "Whole readings are built around it" : "How one comes to this, step by step"}:\n${readings.join("\n")}` : "",
    reading(source, id, lists),
  ]
    .filter(Boolean)
    .join("\n\n"));
}

export function open(id: string): string | null {
  const d = developments().get(id);
  if (d) return `# ${plain(d.title)}\nReading ${id}. ${addressOf(id)}\n${DRAFT}\n\n${plain(reading(d.source, id))}`;
  const soon = gathered().get(id);
  if (soon) return `# ${plain(soon.title)}\nThis reading is still to be written. Its statements stand together at ${addressOf(id)}`;
  const a = loadAtom(id);
  if (!a) return null;
  if (a.kind === "solution") return `This is the solution of ${a.solves}. It is not shown here. To help somebody with the exercise ${a.solves}, or to review an answer to it, call answer_key with that id.`;
  const x = incoming(id);
  const parts = [`# ${nameOf(id)}\n${kindName(a.kind)} ${id}. ${addressOf(id)}\n${DRAFT}`, plain(a.body), leanOf(a)];
  if (a.proves) parts.push(`It proves: ${nameOf(a.proves)} (${a.proves})`);
  if (a.kind === "problem") parts.push(x.solutions.length ? `The library has a solution, which is not shown here. ${HELP(id)}` : "The library has no solution to it.");
  const page = teaching(id);
  if (page) parts.push(plain(page));
  if (a.kind === "technique") {
    const work = acrossSubjects(occurrences(id)).slice(0, 12);
    if (work.length) parts.push(`At work, among ${x.atWork.length} proofs, in:\n${work.map((o) => line(o.about, loadAtom(o.proof)?.techniques?.find((t) => t.atom === id && isSentence(t.citation ?? ""))?.citation)).join("\n")}`);
  }
  if (x.proofs.length) parts.push(`Proofs in the library:\n${x.proofs.map((p) => line(p)).join("\n")}`);
  const shown = shownIn(id);
  if (shown.length) parts.push(`Readings that lead to it:\n${shown.map((r) => `- ${plain(r.title)} (${r.id}) ${addressOf(r.id)}`).join("\n")}`);
  return parts.join("\n\n");
}

const MOST = 25;
export function connections(id: string): string | null {
  const a = loadAtom(id);
  if (!a) return null;
  const x = incoming(id);
  const list = (title: string, lines: string[]) => (lines.length ? `${title} (${lines.length})\n${lines.slice(0, MOST).join("\n")}${lines.length > MOST ? `\n- and ${lines.length - MOST} more` : ""}` : "");
  const lists = (title: string, ids: string[]) => list(title, ids.map((i) => line(i)));
  const techniques = [...new Set([id, ...x.proofs].flatMap((p) => (loadAtom(p)?.techniques ?? []).map((t) => t.atom)))].filter(hasAtom);
  const said = [
    list("It needs", (a.requires ?? []).filter((r) => hasAtom(r.atom)).map((r) => line(r.atom, r.reason))),
    list("How it is related", (a.relations ?? []).filter((r) => hasAtom(r.target)).map((r) => line(r.target, `${r.relation.replaceAll("-", " ")}. ${r.reason ?? ""}`))),
    lists("Related to it, as they say themselves", x.relatedBy),
    lists("Techniques at work in it or in its proofs", techniques),
    lists("Proofs in which this technique is at work", x.atWork),
    lists("Comparisons", x.comparisons),
    lists("Examples", x.examples),
    lists("False claims near it", x.falseClaims),
    lists("Used by", x.usedBy),
    lists("Problems", x.problems),
  ].filter(Boolean);
  return `# ${nameOf(id)} (${id})\n\n${said.length ? said.join("\n\n") : "The library records no connection of it."}`;
}

const items = (title: string, l: string[]) => (l.length ? `${title}\n${l.map((x) => `- ${x}`).join("\n")}` : "");
/** An exercise with everything that the library says of it. It holds the answer. */
export function key(id: string): string | null {
  const x = exercise(id);
  if (!x) {
    const said = fixed(id);
    return said && afar(said.replace(REF, (_, i: string, w?: string) => w ?? nameOf(i)));
  }
  const own = ownFromMemory(id);
  return afar([
    own
      ? `Two exercises have this id. Ask which one the person sees, unless you know.\n\nThe first stands on the page of ${id.split("/")[0]}:\n${own.question}\n\n${own.hints?.length ? `${items("Hints that the page offers, one after the other:", own.hints)}\n\n` : ""}One good answer from the library. Any other correct route is as good.\n${own.answer}\n\nThe second is the general question that the site asks when somebody comes back to the theorem later:`
      : "",
    `Exercise ${id}\n${x.question}`,
    x.hints?.length ? items("Hints that the page offers, one after the other:", x.hints) : "",
    x.answer ? `One good answer from the library. Any other correct route is as good.\n${x.answer}` : "The library has no answer to this exercise.",
    x.rubric ? items("What any correct answer must establish:", x.rubric.must) : "The library says nothing about what an answer must establish.",
    x.rubric ? items("What may be used without proof, besides what the exercise gives:", x.rubric.may_use) : "",
    x.rubric ? items("Mistakes that are likely here:", x.rubric.mistakes) : "",
  ]
    .filter(Boolean)
    .join("\n\n"));
}
