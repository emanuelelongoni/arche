// Exercises with a fixed answer as text, with their keys and reasons: for an assistant that helps somebody with one.
// A pile is `<reading or atom>#<name>`, and what is in it has an id of its own.
import { checkAsWritten, type RawCheck } from "../developments.ts";
import { drillAsWritten, familyAsWritten, pileAsWritten, type RawDrill } from "../drills.ts";

const letter = (i: number) => String.fromCharCode(97 + i);
const list = (l: string[]) => l.map((o, i) => `(${letter(i)}) ${o}`).join("\n");
const places = (a: unknown) => [a].flat().map((i) => `(${letter(Number(i))})`).join(", ") || "none of them";
const pictures = (s: string) => s.replace(/^!\[([\w-]+)\]\s*$/gm, "(A picture stands here on the page.)");

function drill(d: RawDrill): string[] {
  if (d.form === "make") return ["An example is to be built, and a small program on the page tests it. There are many right answers."];
  if (d.form === "yesno") return [`Answer: ${d.answer ? "yes" : "no"}`];
  const options = (d.lines ?? d.options ?? d.tools)?.map(String);
  if (d.form === "numbers" || !options) {
    const said = [d.answer].flat().map(String);
    return [d.rows ? `Answers:\n${d.rows.map((r, i) => `- ${r}: ${said[i]}`).join("\n")}` : `Answer: ${said.join(", ")}`];
  }
  return [
    `${d.lines ? "The lines, one of which is at fault" : d.many ? "Options, of which several or none may be right" : "Options"}:\n${list(options)}`,
    `Answer: ${places(d.answer)}`,
    d.notes?.some(Boolean) ? `On the options:\n${d.notes.flatMap((n, i) => (n ? [`(${letter(i)}) ${n}`] : [])).join("\n")}` : "",
  ];
}

function check(c: RawCheck): string[] {
  if (c.choice) return [`Options:\n${list(c.choice.options.map(String))}`, `Answer: ${places(c.choice.answer)}`];
  if (c.number) return [`Answer: ${c.number.answer}`];
  if (c.table) return [`Answers:\n${c.table.rows.map((r) => `- ${r.label}: ${r.answers.map((a, j) => `${c.table!.columns[j]} = ${a}`).join(", ")}`).join("\n")}`];
  if (c.expression) return [`Accepted: ${c.expression.accept.join(", ")}`];
  if (c.match) return [`Answers:\n${c.match.left.map((l, i) => `- ${l}: ${c.match!.right[c.match!.answer[i]]}`).join("\n")}`];
  if (c.blanks) return [`The sentence, with its blanks filled:\n${c.blanks.text.replace(/\{\{(\d+)\}\}/g, (_, n: string) => `[${c.blanks!.items[Number(n) - 1].options[c.blanks!.items[Number(n) - 1].answer]}]`)}`];
  // The answer gives for each sentence its place, counted from 0.
  if (c.order) return [`In the right order:\n${c.order.items.map((s, i) => [c.order!.answer[i], s] as const).sort((x, y) => x[0] - y[0]).map(([at, s]) => `${at + 1}. ${s}`).join("\n")}`];
  if (c.locate) return [`About the proof ${c.locate.proof}. Its right steps: ${c.locate.answer.map((s) => s.slice(1)).join(", ")}`];
  return [];
}

const words = (t: string | Record<string, string>) => (typeof t === "string" ? t : Object.values(t).join("\n"));
const text = (id: string, question: string, answers: string[], why: string) => pictures([`Exercise ${id}\n${question}`, ...answers, `Why: ${why}`].filter(Boolean).join("\n\n"));

function one(id: string): string | null {
  const d = drillAsWritten(id);
  if (d) return text(id, d.question, drill(d), d.explanation);
  const f = familyAsWritten(id);
  if (f) return text(id, words(f.question), ["Its values change each time, and stand here as names in braces. So ask which ones the person sees, and work the answer out by the reason below."], words(f.explanation));
  const c = checkAsWritten(id);
  return c && text(id, c.question ?? "", check(c), c.explanation ?? "");
}

/** The questions of a pile, or one of them, with their answers. */
export function fixed(id: string): string | null {
  const pile = pileAsWritten(id);
  if (!pile) return one(id);
  const all = pile.items.map((i) => ("family" in i ? i.family : "check" in i ? i.check : ("use" in i && i.use) || (i as RawDrill).id));
  return [`${pile.title} (${id})`, ...all.map((i) => one(i) ?? `Exercise ${i}: the library has no key for it.`)].join("\n\n---\n\n");
}
