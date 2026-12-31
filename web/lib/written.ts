// The inquiries that are written out in chapters: library/inquiries/<name>/text.md. The README there gives the form.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { blocks, parse, type Text } from "../inquiry/parse.js";
import { developments } from "./developments";
import { inline, md, plainText } from "./render";
import { hasAtom, ROOT } from "./repo";
import { saidOfPiece, wordsOf } from "./said";
import { signsIn } from "./study/words";

export type View =
  | { type: "text" | "found"; html: string }
  | { type: "h2"; id: string; html: string }
  | { type: "law"; title: string; html: string }
  /** `said`: what its own words, and those of its chapter, say of its colours (lib/said.ts). */
  | { type: "piece"; name: string; said: string }
  | { type: "read"; title: string; html: string }
  /** `title` is the name under which the reader's own text is listed. */
  | { type: "try"; id: string; name: string; title: string; signs: string[]; html: string; more: { label: string; html: string }[] }
  | { type: "answer"; id: string; title: string; signs: string[]; html: string; before: { id: string; title: string; html: string }[] }
  | { type: "ours"; html: string };
export interface Chapter {
  title: string;
  ask: string;
  plain: string;
  blocks: View[];
}
export interface Written {
  name: string;
  colour: string;
  plain: string;
  question: string;
  chapters: Chapter[];
}

const WHEN = ["At the beginning", "Then", "Later", "At the end"];
/** The reader's text is kept under this name, so it never changes. */
export const keptAs = (inquiry: string, block: string) => `inquiry.${inquiry}/${block}`;

const g = globalThis as typeof globalThis & { __archeWritten?: Map<string, Written | null> };

export function written(name: string): Written | null {
  const all = (g.__archeWritten ??= new Map());
  if (!all.has(name)) all.set(name, read(name));
  return all.get(name)!;
}

function read(name: string): Written | null {
  const file = path.join(ROOT, "library/inquiries", name, "text.md");
  if (!existsSync(file)) return null;
  const text = parse(readFileSync(file, "utf8"));
  return { name, colour: text.colour, plain: plainText(text.title), question: inline(links(text.question)), chapters: text.chapters.map((c) => chapter(name, text, c)) };
}

const has = (reading: string) => developments().has(reading);
/** `R:` is a reading, `Q:` an inquiry and `A:` an entry of the library. The words of a link to a reading or an entry that is not here stay without it. */
const links = (s: string) => s.replace(/\[([^\]]+)\]\(([RQA]):([^)\s]+)\)/g, (_, words: string, kind: string, id: string) => (kind === "Q" ? `[${words}](/inquiry/${id})` : kind === "A" ? (hasAtom(id) ? `[${words}](/atom/${id})` : words) : has(id) ? `[${words}](/read/${id})` : words));
const html = (s: string) => md(links(s));
const slug = (s: string) => plainText(s).toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");

/** The code of each piece of an inquiry: the methods of `pieces` in its script. */
function codeOf(name: string): Map<string, string> {
  const file = path.join(ROOT, "library/inquiries", name, "pieces.js");
  const parts = existsSync(file) ? readFileSync(file, "utf8").split(/^  (?:async )?"?([\w-]+)"?(?:\(|: )/m).slice(1) : [];
  return new Map(parts.flatMap((p, i) => (i % 2 ? [] : [[p, parts[i + 1]] as const])));
}

function chapter(name: string, text: Text, c: Text["chapters"][number]): Chapter {
  const plain = plainText(c.title);
  const question = plainText(text.question);
  const code = codeOf(name);
  return {
    title: inline(c.title),
    ask: inline(c.ask),
    plain,
    blocks: blocks(c.body).flatMap((b): View[] => {
      if (b.kind === "text") return [{ type: "text", html: html(b.text) }];
      if (b.kind === "h2") return [{ type: "h2", id: slug(b.text), html: inline(b.text) }];
      const [first, ...more] = b.parts;
      switch (b.kind) {
        case "piece":
          return [{ type: "piece", name: b.arg, said: saidOfPiece(`${c.body} ${wordsOf(code.get(b.arg) ?? "")}`) }];
        case "law":
          return [{ type: "law", title: inline(b.arg), html: html(first.text) }];
        case "read": {
          const [to, title] = b.arg.split(" | ");
          return has(to.slice(2)) ? [{ type: "read", title: inline(links(`[${title}](${to})`)), html: html(first.text) }] : [];
        }
        case "try":
          return [{ type: "try", id: keptAs(name, b.arg), name: b.arg, title: `${plainText(text.title)}: ${plain}`, signs: signsIn(first.text), html: html(first.text), more: more.map((p) => ({ label: p.label === "Ours" ? "Our answer" : p.label, html: html(p.text) })) }];
        case "answer": {
          const at = (stage: number) => ({ id: keptAs(name, `answer${stage}`), title: `${question} ${WHEN[stage]}` });
          return [{ type: "answer", ...at(+b.arg), signs: signsIn(first.text), html: html(first.text), before: WHEN.slice(0, +b.arg).map((when, i) => ({ ...at(i), html: `<p>${when}</p>` })) }];
        }
        default:
          return [{ type: b.kind, html: html(first.text) }];
      }
    }),
  };
}
