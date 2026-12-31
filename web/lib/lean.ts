// The formal statement behind a certificate: what Lean was given to prove, cut out of its file. Server only.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { brotliDecompressSync } from "node:zlib";
import { PACK, ROOT } from "./repo";

export interface Formal {
  /** As it stands in the file, up to where the proof begins. */
  statement: string;
  /** The file, from the top of the repository, and the first line of the statement in it. */
  path: string;
  line: number;
}

const DECLARES = /^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*)(theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque)\s+([^\s:({\[⦃]+)/;
/** So many lines of a definition are shown; a statement is shown whole. */
const LINES = 60;

/** Where a proof or a value begins: the first `:=` outside all brackets that does not belong to a `let` or `have`. */
function endOf(text: string): number {
  let deep = 0;
  let own = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (text.startsWith("--", i)) i = Math.max(i, (text.indexOf("\n", i) + text.length) % text.length - 1);
    else if ("([{⟨⦃".includes(c)) deep++;
    else if (")]}⟩⦄".includes(c)) deep--;
    else if (deep === 0 && /\s/.test(text[i - 1] ?? " ") && /^(?:let|have|letI|haveI)\s/.test(text.slice(i, i + 6))) own++;
    else if (deep === 0 && text.startsWith(":=", i)) {
      if (!own) return i;
      own--;
    } else if (deep === 0 && /^\n\s*\|/.test(text.slice(i, i + 40)) && !own) return i;
  }
  return text.length;
}

/** The statement of a declaration by its full name, or null where the file does not have it in so many words. */
export function statementIn(source: string, name: string): Omit<Formal, "path"> | null {
  const lines = source.split("\n");
  const open: string[] = [];
  let comment = 0;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (comment || /^\s*\/-/.test(line)) {
      comment += (line.match(/\/-/g)?.length ?? 0) - (line.match(/-\//g)?.length ?? 0);
      continue;
    }
    const scope = /^(namespace|section|noncomputable section|public section|mutual|end)\b\s*([^\s]*)/.exec(line);
    if (scope) {
      if (scope[1] === "end") open.pop();
      else open.push(scope[1] === "namespace" ? scope[2] : "");
      continue;
    }
    const d = DECLARES.exec(line);
    if (!d) continue;
    const full = d[3].startsWith("_root_.") ? d[3].slice(7) : [...open.filter(Boolean), d[3]].join(".");
    if (full !== name) continue;
    // To the next thing at the edge of the page.
    let to = i + 1;
    while (to < lines.length && (/^\s/.test(lines[to]) || /^[|})\]]/.test(lines[to]) || (!lines[to] && /^\s+\S/.test(lines[to + 1] ?? "")))) to++;
    const text = lines.slice(i, to).join("\n");
    const proved = d[2] === "theorem" || d[2] === "lemma";
    const shown = (proved ? text.slice(0, endOf(text)) : text.split("\n").slice(0, LINES).join("\n")).trimEnd();
    return { statement: shown, line: i + 1 };
  }
  return null;
}

export const FILE = path.join(PACK, "lean.br");
export type Packed = Record<string, [path: string, line: number, statement: string]>;

let packed: Packed | undefined;
/** The formal statement by the name of its declaration and its file. */
export function formal(name: string, file: string): Formal | null {
  // The checkout goes first, as in repo.ts, and only files of Lean are read.
  if (/^lean\/[\w/.-]+\.lean$/.test(file) && !file.includes("..") && existsSync(path.join(/*turbopackIgnore: true*/ ROOT, file))) {
    const s = statementIn(readFileSync(path.join(/*turbopackIgnore: true*/ ROOT, file), "utf8"), name);
    return s && { ...s, path: file };
  }
  if (!packed) packed = existsSync(FILE) ? (JSON.parse(brotliDecompressSync(readFileSync(FILE)).toString("utf8")) as Packed) : {};
  const p = Object.hasOwn(packed, name) ? packed[name] : undefined;
  return p ? { path: p[0], line: p[1], statement: p[2] } : null;
}
