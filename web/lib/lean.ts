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
  /** Whether it is a theorem. Otherwise it is a definition, and Lean has accepted it. */
  proved: boolean;
  /** The `universe`, `variable`, `include` and `omit` lines in force where it stands. Not all of them count for it: Certificate.tsx says which. */
  given: string;
}

const DECLARES = /^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*)(theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque)\s+([^\s:({\[⦃]+)/;

/** Where a proof begins: at `where`, or at the first `:=` outside all brackets that does not belong to a `let` or `have`. */
function endOf(text: string): number {
  let deep = 0;
  let own = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (text.startsWith("--", i)) i = Math.max(i, (text.indexOf("\n", i) + text.length) % text.length - 1);
    else if ("([{⟨⦃".includes(c)) deep++;
    else if (")]}⟩⦄".includes(c)) deep--;
    else if (deep === 0 && /\s/.test(text[i - 1] ?? " ") && /^(?:let|have|letI|haveI)\s/.test(text.slice(i, i + 6))) own++;
    else if (deep === 0 && /\s/.test(text[i - 1] ?? " ") && /^where(?:\s|$)/.test(text.slice(i, i + 6))) return i;
    else if (deep === 0 && text.startsWith(":=", i)) {
      if (!own) return i;
      own--;
    }
  }
  return text.length;
}

/** The statement of a declaration by its full name, or null where the file does not have it in so many words. */
export function statementIn(source: string, name: string): Omit<Formal, "path"> | null {
  const lines = source.split("\n");
  // What stands around a line: the namespaces and sections, each with what it assumes for everything in it.
  const open: { name: string; given: string[] }[] = [{ name: "", given: [] }];
  const once: string[] = [];
  let comment = 0;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (comment || /^\s*\/-/.test(line)) {
      comment += (line.match(/\/-/g)?.length ?? 0) - (line.match(/-\//g)?.length ?? 0);
      continue;
    }
    const scope = /^(namespace|section|noncomputable section|public section|mutual|end)\b\s*([^\s]*)/.exec(line);
    if (scope) {
      if (scope[1] !== "end") open.push({ name: scope[1] === "namespace" ? scope[2] : "", given: [] });
      else if (open.length > 1) open.pop();
      continue;
    }
    if (/^(?:variable|include|omit|universe)\b/.test(line)) {
      let to = i + 1;
      while (to < lines.length && /^\s+\S/.test(lines[to])) to++;
      const text = lines.slice(i, to).join("\n");
      // With `in` at its end it holds for the next declaration only.
      if (/\bin$/.test(text.trimEnd())) once.push(text);
      else open.at(-1)!.given.push(text);
      i = to - 1;
      continue;
    }
    const d = DECLARES.exec(line);
    if (!d) continue;
    const own = once.splice(0);
    // Universes may stand behind the name: `theorem witness.{u}`.
    const called = d[3].replace(/\.$/, "");
    const full = called.startsWith("_root_.") ? called.slice(7) : [...open.map((o) => o.name).filter(Boolean), called].join(".");
    if (full !== name) continue;
    // To the next thing at the edge of the page.
    let to = i + 1;
    while (to < lines.length && (/^\s/.test(lines[to]) || /^[|})\]]/.test(lines[to]) || (!lines[to] && /^\s+\S/.test(lines[to + 1] ?? "")))) to++;
    const text = lines.slice(i, to).join("\n");
    const proved = d[2] === "theorem" || d[2] === "lemma";
    const shown = (proved ? text.slice(0, endOf(text)) : text).trimEnd();
    return { statement: shown, line: i + 1, proved, given: [...open.flatMap((o) => o.given), ...own].join("\n") };
  }
  return null;
}

export const FILE = path.join(PACK, "lean.br");
export type Packed = Record<string, Formal>;

let packed: Packed | undefined;
/** The formal statement by the name of its declaration and its file. */
export function formal(name: string, file: string): Formal | null {
  // The checkout goes first, as in repo.ts, and only files of Lean are read.
  if (/^lean\/[\w/.-]+\.lean$/.test(file) && !file.includes("..") && existsSync(path.join(/*turbopackIgnore: true*/ ROOT, file))) {
    const s = statementIn(readFileSync(path.join(/*turbopackIgnore: true*/ ROOT, file), "utf8"), name);
    return s && { ...s, path: file };
  }
  if (!packed) packed = existsSync(FILE) ? (JSON.parse(brotliDecompressSync(readFileSync(FILE)).toString("utf8")) as Packed) : {};
  return Object.hasOwn(packed, name) ? packed[name] : null;
}
