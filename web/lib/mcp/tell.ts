// The library in plain text, for an assistant and not for a page: Markdown with LaTeX, and names with their ids.
import { developments, shownIn } from "../developments";
import { gathered } from "../inquiries";
import { exercise } from "../review/exercise";
import { atomTitle } from "../render";
import { hasAtom, incoming, KIND, kindName, loadAtom, type Atom } from "../repo";
import { answer } from "../search/search";
import { acrossSubjects, isSentence, occurrences } from "../techniques";

export const SITE = "https://www.arche.academy";
const DRAFT = "Status: draft. The owner of Archē has not accepted it yet.";

const REF = /\[\[([\w.-]+)(?:\|([^\]]+))?\]\]/g;
/** What an atom is called: its title, or its first words. */
export function nameOf(id: string): string {
  const title = atomTitle(id);
  if (title !== id) return title.replace(REF, (_, i: string, w?: string) => w ?? atomTitle(i));
  const text = (loadAtom(id)?.body ?? "").replace(/\s+/g, " ").trim();
  return text.length > 140 ? `${text.slice(0, 140)}…` : text || id;
}
const plain = (s: string) => s.replace(REF, (_, id: string, w?: string) => `${w ?? nameOf(id)} (${id})`).trim();
const addressOf = (id: string) => (developments().has(id) || gathered().has(id) ? `${SITE}/read/${id}` : `${SITE}/atom/${id}`);
const line = (id: string, why = "") => `- ${kindName(loadAtom(id)?.kind ?? "reading")}: ${nameOf(id)} (${id})${why ? `. ${plain(why)}` : ""}`;

const READINGS = ["reading", "reading to come"];
/** What the other tools can open: atoms and readings, without the solutions, which nobody asked for. */
const ALL = new Set([...READINGS, ...Object.keys(KIND).filter((k) => k !== "solution")]);

export async function find(asked: string, kind: string | undefined, most: number): Promise<string> {
  const { hits } = await answer(asked, { most, kinds: !kind ? ALL : new Set(kind === "reading" ? READINGS : [kind]) });
  if (!hits.length) return `Nothing in the library answers to "${asked}". That may mean that Archē does not have it yet.`;
  return hits
    .map(({ doc: { id } }) => {
      const d = developments().get(id) ?? gathered().get(id);
      return d ? `- Reading: ${plain(d.title)} (${id}) ${addressOf(id)}` : `${line(id)} ${addressOf(id)}`;
    })
    .join("\n");
}

const leanOf = (a: Atom) =>
  a.lean?.declaration
    ? `Lean: ${a.lean.declaration}${a.lean.status ? `, ${a.lean.status}` : ""}${a.lean.scope ? `. Scope: ${plain(String(a.lean.scope))}` : ""}`
    : "Lean: no certificate is recorded.";

/** A reading, with what the page folds away marked as such, and without the answers to its exercises. */
function reading(source: string, page: string): string {
  return source
    .replace(/^\[\^[\w-]+\]:\s*(?:!\[[^\]]*\]\s*)?/gm, "Note in the margin: ")
    .replace(/\[([^\]]+)\]\[\^[^\]]+\]/g, "$1")
    .replace(/^:::write\s+(\S+)[^\n]*\n([\s\S]*?)^:::\s*$/gm, (_, name: string, text: string) => `EXERCISE ${page}/${name}, to be answered in writing:\n${text.split(/^\+\+\+/m)[0].trim()}\n(The library has hints and an answer, which are not shown here.)`)
    .replace(/^:::pause[^\n]*\n([\s\S]*?)^:::\s*$/gm, (_, text: string) => {
      const [question, ...rest] = text.split(/^\+\+\+[^\n]*$/m);
      return `QUESTION TO STOP AT: ${question.trim()}\n(Folded away on the page until the reader opens it: ${rest.join("\n").trim()})`;
    })
    .replace(/^::(?:check|drills)\s+(\S+).*$/gm, `(An exercise with a fixed answer stands here on the page.)`)
    .replace(/^::(?:proofs|live)\s.*$/gm, "(A picture or an instrument stands here on the page.)")
    .replace(/^::(?:atom|problem)\s+(\S+)\s*$/gm, (_, id: string) => `${kindName(loadAtom(id)?.kind ?? "")} (${id}): ${plain(loadAtom(id)?.body ?? "")}`)
    .replace(/^:::atom\s+(\S+)(?:\s*\|\s*(.*))?$/gm, (_, id: string, name?: string) => `**${name ?? nameOf(id)}** (${id})`)
    .replace(/^:::\s*$/gm, "")
    .replace(/\]\(\/(atom|read)\//g, `](${SITE}/$1/`)
    .trim();
}

export function open(id: string): string | null {
  const d = developments().get(id);
  if (d) return `# ${plain(d.title)}\nReading ${id}. ${addressOf(id)}\n${DRAFT}\n\n${reading(plain(d.source), id)}`;
  const soon = gathered().get(id);
  if (soon) return `# ${plain(soon.title)}\nThis reading is still to be written. Its statements stand together at ${addressOf(id)}`;
  const a = loadAtom(id);
  if (!a) return null;
  if (a.kind === "solution") return `This is the solution of ${a.solves}. It is not shown here. For reviewing an answer that is already written, answer_key gives it with the exercise ${a.solves}.`;
  const x = incoming(id);
  const parts = [`# ${nameOf(id)}\n${kindName(a.kind)} ${id}. ${addressOf(id)}\n${DRAFT}`, plain(a.body), leanOf(a)];
  if (a.proves) parts.push(`It proves: ${nameOf(a.proves)} (${a.proves})`);
  if (a.kind === "problem") parts.push(x.solutions.length ? "The library has a solution, which is not shown here." : "The library has no solution to it.");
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
/** What the site's own reviewer is given. It holds the answer. */
export function key(id: string): string | null {
  const x = exercise(id);
  if (!x) return null;
  return [
    `Exercise ${id}\n${x.question}`,
    x.answer ? `One good answer from the library. Any other correct route is as good.\n${x.answer}` : "The library has no answer to this exercise.",
    x.rubric ? items("What any correct answer must establish:", x.rubric.must) : "The library says nothing about what an answer must establish.",
    x.rubric ? items("What may be used without proof, besides what the exercise gives:", x.rubric.may_use) : "",
    x.rubric ? items("Mistakes that are likely here:", x.rubric.mistakes) : "",
  ]
    .filter(Boolean)
    .join("\n\n");
}
