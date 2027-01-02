// An exercise by its id, as the reviewer is given it: from the library and never from the browser.
import { parse } from "yaml";
import { blocks } from "../../inquiry/parse.js";
import { formOf, wordsOf, type Form, type Item } from "../form.ts";
import { onSite } from "../subjectKeys.ts";
import { incoming, listDir, loadAtom, readText } from "../repo.ts";

/** What library/rubrics says of an exercise. */
export interface Rubric {
  must: string[];
  may_use: string[];
  mistakes: string[];
}
export interface Exercise {
  id: string;
  /** Both in Markdown with LaTeX. The answer may be empty. */
  question: string;
  answer: string;
  /** What the page offers to whoever is stuck, one after the other. The reviewer is not given them. */
  hints?: string[];
  rubric?: Rubric;
  /** What stands before the exercise on its page or in its reading, without pictures, drills and other exercises. */
  before?: string;
}

let rubrics: Map<string, Rubric> | undefined;
const rubricOf = (id: string) =>
  (rubrics ??= new Map(
    listDir("library", "rubrics")
      .filter((f) => f.endsWith(".yaml"))
      .flatMap((f) => Object.entries(parse(readText("library", "rubrics", f)) as Record<string, Rubric>)),
  )).get(id);

/** Links to atoms become their names; pictures and marks of notes go. */
const plain = (s: string) =>
  s
    .replace(/\[\[([\w.-]+)(?:\|([^\]]+))?\]\]/g, (_, id: string, words?: string) => words ?? loadAtom(id)?.title ?? id)
    .replace(/^!\[[^\]]*\](?:\([^)]*\))?\s*$/gm, "")
    .replace(/\[([^\]]+)\]\[\^[^\]]+\]/g, "$1")
    .trim();

/** The text that a reader has met before the exercise: it holds the words and the results that the question takes for granted. */
const readBefore = (items: Item[], notes: Form["notes"]) =>
  plain(
    items
      .filter((i) => i.type !== "write" && i.type !== "recall")
      .map((i) => `${(i.type === "told" || i.type === "claim") && i.title ? `**${i.title}**\n` : ""}${wordsOf(i, notes)}`)
      .join("\n\n"),
  ).replace(/\n{3,}/g, "\n\n");

/** What stands in `:::write <name> …` on a page or in a reading: the question, hints, and one good answer. */
function written(page: string, name: string): Omit<Exercise, "id"> | null {
  if (!onSite(page)) return null;
  for (const folder of ["pages", "developments"]) {
    if (!listDir("library", folder).includes(`${page}.md`)) continue;
    const { items, notes } = formOf(readText("library", folder, `${page}.md`).replace(/^---\n[\s\S]*?\n---\n/, ""));
    const at = items.findIndex((i) => i.type === "write" && i.name === name);
    const x = items[at];
    if (x?.type !== "write") continue;
    return { before: readBefore(items.slice(0, at), notes), question: plain(x.text), answer: plain(x.answers.join("")), hints: x.hints.map(plain) };
  }
  return null;
}

/** A task of an inquiry, or its question where it is asked again (`answer0` to `answer3`). */
function asked(inquiry: string, name: string): Omit<Exercise, "id"> | null {
  if (!/^[\w-]+$/.test(inquiry) || !listDir("library", "inquiries", inquiry).includes("text.md")) return null;
  const [, ...chapters] = readText("library", "inquiries", inquiry, "text.md").split(/^# /m);
  const stage = /^answer([0-3])$/.exec(name)?.[1];
  for (const c of chapters) {
    const all = blocks(c.split("\n").slice(2).join("\n"));
    const at = all.findIndex((b) => (stage ? b.kind === "answer" && b.arg === stage : b.kind === "try" && b.arg === name));
    const here = all[at];
    if (!here || !("parts" in here)) continue;
    const next = all[at + 1];
    const ours = stage ? next?.kind === "ours" && next.parts[0].text : here.parts.find((p) => p.label === "Ours")?.text;
    // The other tasks are left out, as everywhere: they are not what the reader is asked now.
    const before = all.slice(0, at).flatMap((b) => ("text" in b ? [b.text] : b.kind === "law" ? [`**${b.arg}**`, b.parts[0].text] : []));
    return { before: plain(before.join("\n\n")), question: plain(here.parts[0].text), answer: plain(ours || "") };
  }
  return null;
}

/**
 * A statement to be written down without the page, with its proof: `<atom>/from-memory`, and `~2` after it for the
 * second time. Only a statement with a title can be asked for.
 */
export function fromMemory(atom: string): Omit<Exercise, "id"> | null {
  const a = loadAtom(atom);
  const proof = incoming(atom).proofs[0];
  if (a?.kind !== "statement" || !a.title || !proof) return null;
  return {
    question: `Without looking: what does “${a.title}” say, and why is it true? Write the statement with all it assumes, and then a proof, or at least its idea.`,
    answer: plain(`${a.body}\n\n**Proof.** ${loadAtom(proof)?.body ?? ""}`),
  };
}

/** What a page asks in its own box under the name `from-memory`, where the general question of `fromMemory` stands before it. */
export function ownFromMemory(id: string): Omit<Exercise, "id"> | null {
  const [page, name, more] = id.split("/");
  return name === "from-memory" && more === undefined && fromMemory(page) ? written(page, name) : null;
}

/** A question at the end of a path, from library/problems/paths: `practice.<inquiry>/<part>.<name>`. */
function practised(inquiry: string, name: string): Omit<Exercise, "id"> | null {
  const [part, which, more] = name.split(".");
  if (more !== undefined || part !== "review" || !listDir("library", "problems", "paths").includes(`${inquiry}.yaml`)) return null;
  const all = parse(readText("library", "problems", "paths", `${inquiry}.yaml`)) as { review: { id: string; ask: string; answer: string }[] };
  const q = all.review.find((x) => x.id === which);
  return q ? { question: plain(q.ask), answer: plain(q.answer) } : null;
}

export function exercise(id: string): Exercise | null {
  const [page, name, more] = id.split("/");
  if (more !== undefined) return null;
  if (name && /^from-memory(~\d+)?$/.test(name)) {
    const found = fromMemory(page);
    // A page may also have an exercise of that name.
    if (found) return { id, ...found };
  }
  const problem = name === undefined ? loadAtom(id) : null;
  const found =
    name !== undefined
      ? page.startsWith("inquiry.")
        ? asked(page.slice("inquiry.".length), name)
        : page.startsWith("practice.")
          ? practised(page.slice("practice.".length), name)
        : written(page, name)
      : problem?.kind === "problem"
        ? { question: plain(problem.body), answer: plain(incoming(id).solutions.map((s) => loadAtom(s)?.body ?? "").join("\n\n")) }
        : null;
  return found && { id, ...found, rubric: rubricOf(id) };
}
