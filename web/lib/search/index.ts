// What the search looks through: every page of the site that somebody could want to go to, with its names, its
// words and its formulas. `npm run build` makes it and puts it into the pack; where the library has changed since, it is made again at the first question.
import { begin, failure } from "../diagnostics/probe";
import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";
import other from "../../data/names.json";
import { books } from "../books";
import { byHand, claimOf } from "../false";
import { shelves } from "../chapters";
import { developments } from "../developments";
import { once } from "../once";
import { formOf, wordsOf, type Form } from "../form";
import { gathered, inquiries, plan } from "../inquiries";
import { texText } from "../render";
import { atomHead, atomTexts, incoming, PACK, ROOT } from "../repo";
import { listed } from "../subjectKeys";
import { familyTitle, subjects } from "../subjects";
import { formulasIn, pieces, shortNames, signs, withoutFormulas } from "./formula";
import { fold, words } from "./words";

export interface Doc {
  href: string;
  /** The atom's id, or a name for another page: what the vectors are kept under. */
  id: string;
  /** "statement", "reading", "inquiry", "family" … */
  kind: string;
  /** Its name as Markdown, and as plain text. */
  name: string;
  plain: string;
  /** What it says, in a line, as Markdown. */
  says: string;
  /** Where it stands: the family and the subject. */
  where: string;
  /** Everything it is called, as rows of words. The first is its name. */
  called: string[];
  /** For a problem: the entries on whose pages it stands as an exercise. */
  trains?: string[];
  /** How many of them, from the first, it really trains. */
  most?: number;
  /** How much rests on it. */
  used: number;
  /** What must stand before the name, because the name alone would read as true: "Not true:", "Counterexample to:", or FROM. */
  lead?: string;
  /** What a false claim claims, as Markdown, where its name does not say it. */
  claim?: string;
  /** Whether `claim` is only the beginning, which may well be true. */
  cut?: true;
}
export interface Index {
  docs: Doc[];
  /** All words and pieces of formulas in order, with the first place of each in `at`. */
  terms: string[];
  first: Uint32Array;
  /** For each term, the docs that have it, and how much it says about each, from 0 to 255. */
  at: Uint32Array;
  weight: Uint8Array;
  /** How a word is written most often, for telling somebody what was looked for instead. Empty for a word that only stands in one text. */
  written: string[];
  /** The formulas of each page as rows of signs, one in a line, for comparing them one by one. */
  rows: () => string[];
}

const REF = /\[\[([\w.-]+)(?:\|([^\]]+))?\]\]/g;
type Head = NonNullable<ReturnType<typeof atomHead>>;
/** All atoms, while the index is made. */
let heads = new Map<string, Head>();
/** What an atom is called, as in lib/render.ts, or null when it has only its text. */
function titleOf(id: string): string | null {
  const a = heads.get(id);
  if (!a) return null;
  if (a.title) return a.title;
  const bold = /^\s*\*\*([\s\S]+?)\*\*/.exec(a.body)?.[1].trim().replace(/\.+$/, "").trim();
  return bold ?? (a.kind === "technique" ? (a.details?.name ?? null) : null);
}
/** Links as the words that a reader sees in their place. */
const nameless = (s: string) => once(s, titleOf).replace(REF, (_, id: string, w?: string) => w ?? (titleOf(id) ?? id).replace(REF, "$1"));
const plainText = (s: string) => texText(nameless(s).replace(/\*+/g, ""));
const oneLine = (s: string) => s.replace(/\s+/g, " ").trim();

/** The first words of a text, without cutting a formula. */
function opening(md: string, most: number): string {
  const text = oneLine(
    nameless(md)
      .replace(/^\s*\*\*[\s\S]+?\*\*/, "")
      .replace(/^:.*$|^\s*[|>#].*$/gm, " ")
      .replace(/\$\$/g, "$")
      // The star of a formula stays.
      .replace(/\$[^$]+\$|\*+/g, (m) => (m[0] === "$" ? m : "")),
  );
  const parts = text.match(/\$[^$]+\$\S*|\S+/g) ?? [];
  let long = 0;
  const n = parts.findIndex((p) => (long += p.startsWith("$") ? 9 : p.length + 1) > most);
  return n < 0 ? text : `${parts.slice(0, n).join(" ").replace(/[,.;:]$/, "")} …`;
}

const FALSE = /^(?:Witness for: )?(?:False|Refuted)(?: (?:claim|statement))?(?:\s*\([\s\S]*\))?(?::\s*|[.\s]*$)|\s*\(false\)\.?$/gi;
/** Before words that are only a part of a false claim. Its beginning is often a true sentence that sets the scene. */
export const FROM = "From a false claim:";
/** What follows a claim about how it fails is no part of it. */
const COMMENT = /\s+(?:It fails (?:at|even)|Two relatives, also false|Also false|This is the last inference)\b[\s\S]*$/;
/** "*Claim.*" before the claim is a label and no part of it. */
const LABEL = /^\s*\*?Claim[.:]\*?\s+/;
/** The claim where it is short enough to stand whole, and otherwise how it begins. */
function claimed(body: string, hand?: string): { text: string; cut: boolean } {
  const whole = hand ?? claimOf(body.replace(/^\s*\*\*([\s\S]+?)\*\*/, "")).replace(LABEL, "").replace(COMMENT, "");
  // Another paragraph, a list or a table: more than fits into a line.
  const parts = whole.split(/\n\s*\n(?!\s*\$\$)|\n(?=\s*(?:[-|>#:]|\d+\.\s))/);
  const text = opening(parts[0], 240);
  return { text, cut: parts.length > 1 || /(?:…|:)$/.test(text) };
}
/**
 * How a false claim is called. Where the text itself marks its name as false ("False: …", "… (false)"), or has no
 * name, `said` is the claim. Many claims have a name of their own, and it may be a question, a topic or
 * even the truth ("Not every extension splits"). Nothing is said about such a name, and `claim` is what is claimed.
 * `hand` are words for the claim that somebody wrote by hand; they go before what is read out of the text.
 * With `cut`, there is only the beginning of the claim.
 */
export function falseClaim(a: { title?: string; body: string }, hand?: string): ({ said: string } | { name: string; claim: string }) & { cut?: true } {
  const lead = /^\s*\*\*([\s\S]+?)\*\*/.exec(a.body)?.[1].trim();
  const { text: claim, cut } = claimed(a.body, hand);
  const some = cut ? { cut } as const : {};
  const name = a.title ?? lead;
  if (!name) return { said: claim, ...some };
  const bare = name.replace(FALSE, "").replace(COMMENT, "").trim();
  if (bare !== name.trim() && (!bare || hand)) return { said: claim, ...some };
  // "The middle group need not be normal" is false in one setting and true in general.
  if (bare !== name.trim() && !/\bneed not\b/i.test(bare)) return { said: bare };
  return { name: bare, claim: bare.replace(/\W/g, "") === claim.replace(/\W/g, "") ? "" : claim, ...some };
}

/** A name with formulas as somebody would type it: "the order of S_4" gives order, s4. */
const row = (md: string) => words(md.replace(/\$\$?([^$]+)\$\$?/g, (_, f: string) => ` ${shortNames(f).join(" ") || signs(f).filter((x) => /^\w+$/.test(x)).join(" ")} `), false).join(" ");

interface Entry {
  doc: Omit<Doc, "called">;
  /** Other names, as text. */
  names: string[];
  /** Texts by how much a word in them says. */
  texts: [weight: number, md: string][];
}

const names: Record<string, string[]> = other.names;
/** "bolzano-weierstrass" in an atom's id is a name that its title may leave out. */
const tail = (id: string) => (id.split(".").pop() ?? "").replaceAll("-", " ");

/** A reading as text. What it folds away as the hints and the answer of an exercise is left out: nobody should be led to a reading by it. */
const prose = ({ items, notes }: Form) =>
  items
    .map((i) => wordsOf(i, notes))
    .filter((t) => t.trim())
    .join("\n\n")
    .replace(/^!\[[^\]]*\]\s*$/gm, "")
    .replace(/\[([^\]]*)\]\([^)]*\)/g, "$1");

function* entries(): Generator<Entry> {
  const visible = subjects().filter((s) => listed(s.key));
  const place = new Map(visible.flatMap((s) => s.families.map((f) => [f.name, `${f.title} · ${s.title}`] as const)));
  /** What readings and pages call an atom. */
  const told = new Map<string, Set<string>>();
  const tell = (id: string, name: string) => told.set(id, (told.get(id) ?? new Set()).add(name));
  const forms = [...developments().values()].map((d) => [d, formOf(d.source)] as const);
  for (const [, { items }] of forms) for (const i of items) if (i.type === "told" && i.title) tell(i.id, i.title);

  heads = new Map();
  for (const [id] of atomTexts()) {
    const a = atomHead(id);
    if (a) heads.set(id, a);
  }
  const trains = new Map<string, string[]>();
  const train = (p: string, id: string) => trains.set(p, [...new Set([...(trains.get(p) ?? []), id])]);
  // What it trains comes first; the rest it only uses.
  for (const [p, a] of heads) if (a.kind === "problem") for (const t of incoming(p).practises) train(p, t);
  for (const id of heads.keys()) for (const p of incoming(id).problems) train(p, id);
  // The exercises of a lesson have its name: x.grp.cosets.lagrange.01.
  for (const [p, a] of heads) if (a.kind === "problem" && heads.has(p.replace(/^x\.(.+)\.[^.]+$/, "$1"))) train(p, p.replace(/^x\.(.+)\.[^.]+$/, "$1"));
  for (const [id, a] of heads) {
    // The solution of a problem is not for somebody who looks for the problem.
    if (a.kind === "solution" || !listed(id.split(".")[0])) continue;
    const x = incoming(id);
    const about = a.kind === "refuted-claim" ? a : a.kind === "witness" && titleOf(id) === null && a.refutes ? heads.get(a.refutes) : undefined;
    const untrue = about && falseClaim(about, byHand(about === a ? id : a.refutes!));
    const own = untrue ? ("said" in untrue ? untrue.said : a === about ? untrue.name : untrue.claim || untrue.name) : titleOf(id) ?? (a.refutes && titleOf(a.refutes) ? `Witness for: ${titleOf(a.refutes)}` : null);
    const titled = own !== null;
    const heading = titled ? nameless(own).replace(/^(?:Definition|Theorem|Lemma|Proposition|Corollary|Example|Remark)\s*\(([\s\S]+)\)$/, "$1").replace(/^(?:Witness for: )?(?:False|Refuted)(?: (?:claim|statement))?:\s*/i, "").replace(/^["“]([^"“”]*)["”]\.?$/, "$1") : opening(a.body, 70);
    const name = oneLine(heading.replace(/\*+/g, "")).replace(/^[a-z]/, (c) => c.toUpperCase());
    const main = a.kind !== "problem" && a.kind !== "explanation" && !/\.(?:proof|comparison|witness)/.test(id);
    yield {
      doc: { href: `/atom/${id}`, id, kind: a.kind, name, plain: plainText(name), says: a.gist ? oneLine(nameless(a.gist)) : titled ? opening(a.body, 130) : "", where: place.get(a.cluster) ?? familyTitle(a.cluster), used: x.usedBy.filter((u) => !u.startsWith("x.")).length + x.proofs.length, ...(a.kind === "problem" && trains.has(id) && { trains: trains.get(id), ...(x.practises.length && { most: x.practises.length }) }), ...(untrue && (a !== about ? { lead: untrue.cut ? "Counterexample to a claim that begins:" : "Counterexample to:" } : "said" in untrue ? { lead: untrue.cut ? FROM : "Not true:" } : untrue.claim && { claim: untrue.claim, ...(untrue.cut && { cut: untrue.cut }) })) },
      names: [...(names[id] ?? []), ...(untrue && a === about && titleOf(id) ? [nameless(titleOf(id)!)] : []), ...(main ? [tail(id), ...(told.get(id) ?? [])] : [])],
      texts: textsOf(a),
    };
  }
  for (const [d, form] of forms) {
    const text = prose(form);
    const heads = [...text.matchAll(/^##+ (.+)$/gm)].map((m) => m[1]);
    const told = d.shows.map((id) => nameless(titleOf(id) ?? ""));
    yield {
      doc: { href: `/read/${d.id}`, id: d.id, kind: "reading", name: d.title, plain: plainText(d.title), says: opening(text, 130), where: subjectOf(d.id), used: 12 },
      names: [...(names[d.id] ?? []), tail(d.id)],
      texts: [[1.6, heads.join(". ")], [1.6, told.join(". ")], [1.2, d.id.split(".").slice(1, -1).join(" ").replaceAll("-", " ")], [1, text.slice(0, 2500)], [0.5, text.slice(2500)]],
    };
  }
  const plain = (href: string, id: string, kind: string, name: string, where: string, says = "", used = 12, more: string[] = []): Entry => ({
    doc: { href, id, kind, name, plain: plainText(name), says, where, used },
    names: [...(names[id] ?? []), ...more],
    texts: [[1.5, says]],
  });
  for (const d of gathered().values()) yield plain(`/read/${d.id}`, d.id, "reading to come", d.title, "", "", 2);
  for (const t of plan().trees)
    for (const q of inquiries().filter((q) => q.tree === t.id)) {
      const questions = q.members.map((m) => m.question).join(" ");
      const e = plain(`/inquiry/${q.name}`, `inquiry:${q.name}`, "inquiry", q.title, t.title, q.question === q.title ? q.answer : q.question, q.chapters.length ? 20 : q.designed ? 14 : 3);
      yield { ...e, texts: [...e.texts, [1, `${q.answer} ${q.chapters.map((c) => `${c.title}. ${c.ask}`).join(" ")} ${questions}`]] };
      for (const [i, chapter] of q.chapters.entries()) {
        yield plain(`/inquiry/${q.name}/${i + 1}`, `inquiry:${q.name}/${i + 1}`, "chapter", chapter.title, q.title, chapter.ask);
      }
    }
  for (const book of books()) {
    const e = plain(book.href, `${book.kind}:${book.name}`, book.kind, book.title, book.where, book.question, 22, [book.name]);
    yield { ...e, texts: [...e.texts, [1, book.sections.map((s) => `${s.title} ${s.question}`).join(" ")]] };
  }
  for (const s of visible) {
    yield plain(`/library#${s.key}`, `subject:${s.key}`, "subject", s.title, "", s.families.slice(0, 5).map((f) => f.title).join(", ") + (s.families.length > 5 ? " …" : ""), 60);
    for (const f of s.families) yield plain(`/family/${f.name}`, `family:${f.name}`, "family", f.title, s.title, "", 8, [f.name.replaceAll("-", " ")]);
  }
  for (const s of shelves().values()) for (const c of s.chapters) yield plain(`/library/${s.name}/${c.key}`, `chapter:${s.name}/${c.key}`, "chapter", c.title, s.title, "", 5);
  for (const p of other.pages) yield plain(p.href, `page:${p.href}`, "page", p.name, "", p.says, 10, p.names);
}

function textsOf(a: Head): Entry["texts"] {
  const parts = (a.parts ?? []).map((p) => p?.title ?? "").join(". ");
  const body = nameless(a.body);
  return [[2.4, a.gist ?? ""], [1, `${parts} ${body.slice(0, 900)}`], [0.4, body.slice(900)]];
}

const subjectTitles: Record<string, string> = { grp: "Group theory", ring: "Ring theory", mod: "Modules", fld: "Fields", lin: "Linear algebra", nt: "Number theory", comb: "Combinatorics", ana: "Analysis", prob: "Probability", geo: "Geometry", top: "Topology", phys: "Physics", alg: "Universal algebra", cat: "Categories", logic: "Logic" };
const subjectOf = (dev: string) => subjectTitles[dev.split(".")[1]] ?? "";

/** What a word in the name counts, against one in the text. */
const NAME = 6;
/** Formulas are looked at in the statement, and not in proofs, where everything occurs. */
const STATEMENT = 1600;

export function make(): Index {
  const docs: Doc[] = [];
  const found = new Map<string, number[]>();
  const spelled = new Map<string, Map<string, number>>();
  const rows: string[] = [];
  const put = (term: string, doc: number, weight: number) => {
    const list = found.get(term);
    if (list) list.push(doc, weight);
    else found.set(term, [doc, weight]);
  };
  const spell = (text: string, much: number) => {
    for (const w of fold(text).match(/[a-z]{4,}/g) ?? []) {
      const [s] = words(w);
      if (!s) continue;
      const m = spelled.get(s) ?? new Map<string, number>();
      m.set(w, (m.get(w) ?? 0) + much);
      spelled.set(s, m);
    }
  };
  for (const { doc, names, texts } of entries()) {
    const i = docs.length;
    const called = [...new Set([doc.name, ...names].map(row).filter(Boolean))];
    docs.push({ ...doc, called });
    const count = new Map<string, number>();
    for (const w of new Set(called.flatMap((c) => words(c)))) count.set(w, NAME);
    spell(`${doc.plain} ${names.join(" ")}`, 5);
    for (const [weight, md] of texts) {
      const plain = withoutFormulas(md);
      const all = [...words(plain), ...formulasIn(md).flatMap(shortNames)];
      if (weight >= 1) spell(plain, 1);
      // A long text says a word more often without being more about it.
      const part = weight / (0.45 + (0.55 * all.length) / 110);
      for (const w of all) count.set(w, (count.get(w) ?? 0) + part);
    }
    for (const [w, n] of count) put(w, i, Math.max(1, Math.round((255 * n) / (n + 1.6))));
    rows.push("");
    if (!["proof", "witness", "comparison", "explanation"].includes(doc.kind)) {
      const statement = `${doc.name} ${texts.map((t) => t[1]).join(" ").slice(0, STATEMENT)}`;
      const all = formulasIn(statement).map(signs);
      rows[i] = [...new Set(all.map((r) => r.join(" ")))].join("\n");
      const seen = new Set(all.flatMap(pieces));
      const w = Math.round(255 / (1 + seen.size / 400));
      for (const p of seen) put(p, i, w);
    }
  }
  heads = new Map();
  const terms = [...found.keys()].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const first = new Uint32Array(terms.length + 1);
  let n = 0;
  terms.forEach((t, i) => ((first[i] = n), (n += found.get(t)!.length / 2)));
  first[terms.length] = n;
  const at = new Uint32Array(n);
  const weight = new Uint8Array(n);
  const written = terms.map((t) => [...(spelled.get(t) ?? [])].sort((a, b) => b[1] - a[1])[0] ?? ["", 0]).map(([w, much]) => (much > 1 ? w : ""));
  terms.forEach((t, i) => {
    const list = found.get(t)!;
    for (let j = 0, k = first[i]; j < list.length; j += 2, k++) (at[k] = list[j]), (weight[k] = list[j + 1]);
  });
  return { docs, terms, first, at, weight, written, rows: () => rows };
}

/** Says of which library the index was made: every file with its size and its last change. */
function stamp(): string {
  const h = createHash("sha256");
  for (const at of ["library/atoms", "library/developments", "library/inquiries", "library/treatises", "library/subjects", "library/arcs", "library/atlas", "docs/proposals/levels", "web/data", "web/lib"]) {
    const folder = path.join(/*turbopackIgnore: true*/ ROOT, at);
    if (!existsSync(/*turbopackIgnore: true*/ folder)) continue;
    for (const f of readdirSync(/*turbopackIgnore: true*/ folder, { recursive: true, withFileTypes: true }))
      if (f.isFile()) {
        const file = path.join(/*turbopackIgnore: true*/ f.parentPath, f.name);
        const { size, mtimeMs } = statSync(/*turbopackIgnore: true*/ file);
        h.update(`${file} ${size} ${mtimeMs}\n`);
      }
  }
  return h.digest("hex");
}

/** The index as the build leaves it: the words as JSON, the numbers as they are. */
export const FILES = { words: path.join(PACK, "search.json"), numbers: path.join(PACK, "search.bin"), rows: path.join(PACK, "search-rows.txt") };
export function packed(x: Index): Record<keyof typeof FILES, string | Buffer> {
  return {
    rows: x.rows().join("\f"),
    words: JSON.stringify({ stamp: stamp(), docs: x.docs, terms: x.terms, written: x.written, n: x.at.length }),
    numbers: Buffer.concat([x.first, x.at, x.weight].map((a) => Buffer.from(a.buffer, a.byteOffset, a.byteLength))),
  };
}

const g = globalThis as typeof globalThis & { __archeSearch?: Index };
export function index(): Index {
  if (g.__archeSearch) return g.__archeSearch;
  const end = begin("index");
  try {
    const saved = fromPack();
    g.__archeSearch = saved ?? make();
    end?.(saved ? "packed" : "rebuilt");
    return g.__archeSearch;
  } catch (e) {
    end?.(failure(e));
    throw e;
  }
}

function fromPack(): Index | null {
  if (!existsSync(/*turbopackIgnore: true*/ FILES.words)) return null;
  const { docs, terms, written, n, stamp: of } = JSON.parse(readFileSync(/*turbopackIgnore: true*/ FILES.words, "utf8")) as Pick<Index, "docs" | "terms" | "written"> & { n: number; stamp: string };
  // Where the library itself is, an index of an older library is not used.
  if (existsSync(path.join(/*turbopackIgnore: true*/ ROOT, "library", "atoms")) && of !== stamp()) return null;
  const file = readFileSync(/*turbopackIgnore: true*/ FILES.numbers);
  const all = file.buffer.slice(file.byteOffset, file.byteOffset + file.byteLength);
  const mid = 4 * (terms.length + 1);
  let rows: string[] | undefined;
  return { docs, terms, written, rows: () => (rows ??= readFileSync(/*turbopackIgnore: true*/ FILES.rows, "utf8").split("\f")), first: new Uint32Array(all, 0, terms.length + 1), at: new Uint32Array(all, mid, n), weight: new Uint8Array(all, mid + 4 * n, n) };
}
