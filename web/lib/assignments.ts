// What the reader works on alone at the end of an inquiry, written in library/inquiries. The format is in the README there.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { drillFigure, teachHtml } from "./drills";
import { inline, md, plainText } from "./render";
import { ROOT } from "./repo";

interface Raw {
  id: string;
  title: string;
  question: string;
  good: string[];
  note?: string;
  why?: string;
}
export interface Assignment {
  /** The reader's text is kept under this name, so it never changes. */
  id: string;
  title: string;
  plain: string;
  html: string;
  /** The question as it is written: the signs that the writing help offers are taken from it. */
  source: string;
  good: string[];
  note: string;
  why: string;
}

export function assignments(inquiry: string): Assignment[] {
  const file = path.join(ROOT, "library", "inquiries", `${inquiry}.yaml`);
  if (!existsSync(file)) return [];
  return (parse(readFileSync(file, "utf8")) as Raw[]).map((a) => ({
    id: `inquiry.${inquiry}/${a.id}`,
    title: inline(a.title),
    plain: plainText(a.title),
    html: md(a.question),
    source: a.question,
    good: a.good.map((g) => inline(g)),
    note: a.note ? md(a.note) : "",
    why: a.why ? teachHtml(a.why, drillFigure) : "",
  }));
}
