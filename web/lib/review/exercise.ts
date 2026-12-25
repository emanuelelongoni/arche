// An exercise by its id, as the reviewer is given it: from the library and never from the browser.
import { parse } from "yaml";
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
const readBefore = (lines: string[]) =>
  plain(
    lines
      .join("\n")
      .replace(/^---\n[\s\S]*?\n---\n/, "")
      .replace(/^:::(?:write|recall)\b[\s\S]*?^:::[ \t]*$/gm, "")
      .replace(/^\[\^[^\]]+\]: !\[[^\]]*\](?:\([^)]*\))?[ \t]*$/gm, "")
      .replace(/^::(?!:).*$/gm, "")
      .replace(/^:::(?:atom|claim) \S+(?: \| (.*))?$/gm, (_, title?: string) => (title ? `**${title}**` : ""))
      .replace(/^(?::::.*|\+\+\+.*)$/gm, ""),
  ).replace(/\n{3,}/g, "\n\n");

/** What stands in `:::write <name> …` on a page or in a reading: the question, hints, and one good answer. */
function written(page: string, name: string): Omit<Exercise, "id"> | null {
  for (const folder of ["pages", "developments"]) {
    if (!listDir("library", folder).includes(`${page}.md`)) continue;
    const lines = readText("library", folder, `${page}.md`).split("\n");
    const from = lines.findIndex((l) => l.startsWith(":::write ") && l.split(/[\s|]+/)[1] === name);
    if (from < 0) continue;
    const text = lines.slice(from + 1, lines.findIndex((l, i) => i > from && l.trim() === ":::")).join("\n");
    const [question, ...rest] = text.split(/^(?=\+\+\+)/m);
    return { before: readBefore(lines.slice(0, from)), question: plain(question), answer: plain(rest.filter((t) => !t.startsWith("+++ hint")).map((t) => t.slice(3)).join("\n")) };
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

export function exercise(id: string): Exercise | null {
  const [page, name, more] = id.split("/");
  if (more !== undefined) return null;
  if (name && /^from-memory(~\d+)?$/.test(name)) {
    const found = fromMemory(page);
    return found && { id, ...found };
  }
  const problem = name === undefined ? loadAtom(id) : null;
  const found =
    name !== undefined
      ? written(page, name)
      : problem?.kind === "problem"
        ? { question: plain(problem.body), answer: plain(incoming(id).solutions.map((s) => loadAtom(s)?.body ?? "").join("\n\n")) }
        : null;
  return found && { id, ...found, rubric: rubricOf(id) };
}
