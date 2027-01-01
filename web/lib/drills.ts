// The drills of library/drills, set for a page. The format is in library/drills/README.md.
import { marked } from "./said";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { isBrief, keyOf, writtenOf, type DrillView, type FamilyView, type PileItem, type PileView } from "./drill";
import { escapeHtml, inline, md } from "./render";
import { ROOT, fromPack, listDir, type LeanRecord } from "./repo";
import { signOf, type Signs } from "./study/signs";
import { onSite } from "./subjectKeys";

const DIR = path.join(ROOT, "library", "drills");

export interface RawDrill {
  id: string;
  form: DrillView["form"] | "tool";
  question: string;
  explanation: string;
  options?: string[];
  lines?: string[];
  /** For the form `tool`, whose choices may also stand once at the top of the file. */
  tools?: string[];
  notes?: string[];
  many?: boolean;
  rows?: string[];
  make?: string;
  answer?: unknown;
  marks?: { purpose?: string; load?: 1 | 2 | 3; needs?: string[] };
  lean?: LeanRecord;
}
export interface RawPile {
  name: string;
  title: string;
  show?: number;
  note?: string;
  items: ((Partial<RawDrill> & { use?: undefined }) | { use: string } | { check: string } | { family: string })[];
}

export const DRILLS = "drills.json";
interface DrillPack {
  piles: [string, RawPile][];
  drills: [string, RawDrill][];
  mistakes: RawMistake[];
}
/** What `npm run build` puts into the pack. A drill that stands in its pile unchanged is not written twice. */
export function packedDrills(): DrillPack {
  const { piles, drills } = read();
  const there = new Set<unknown>([...piles.values()].flatMap((p) => p.items));
  return { piles: [...piles], drills: [...drills].filter(([, d]) => !there.has(d)), mistakes: mistakes() };
}
let kept: DrillPack | null | undefined;
const packed = () => (kept === undefined ? (kept = fromPack<DrillPack>(DRILLS)) : kept);

const g = globalThis as typeof globalThis & { __archeDrills?: { piles: Map<string, RawPile>; drills: Map<string, RawDrill> } };

/** Every pile as `<owner>#<name>`, and every fixed drill by its id. */
function read() {
  if (g.__archeDrills) return g.__archeDrills;
  const piles = new Map<string, RawPile>();
  const drills = new Map<string, RawDrill>();
  const all = packed();
  if (all) {
    for (const [name, p] of all.piles) {
      piles.set(name, p);
      for (const i of p.items) if ("form" in i && i.id) drills.set(i.id, i as RawDrill);
    }
    for (const [id, d] of all.drills) drills.set(id, d);
    return (g.__archeDrills = { piles, drills });
  }
  for (const f of existsSync(DIR) ? listDir("library/drills") : []) {
    if (!f.endsWith(".yaml") || f === "background.yaml" || !onSite(f)) continue;
    const file = parse(readFileSync(path.join(DIR, f), "utf8")) as { owner: string; tools?: string[]; piles?: RawPile[] };
    for (const p of file.piles ?? []) {
      piles.set(`${file.owner}#${p.name}`, p);
      for (const i of p.items) if ("form" in i && i.id) drills.set(i.id, (i.form === "tool" && !i.tools ? { ...i, tools: file.tools } : i) as RawDrill);
    }
  }
  return (g.__archeDrills = { piles, drills });
}

interface RawMistake {
  id: string;
  says: string;
  signs: Record<string, unknown>;
  ask: string[];
  /** Those that use an idea of their own page. */
  later?: string[];
  earlier: string[];
}
const m = globalThis as typeof globalThis & { __archeMistakes?: RawMistake[]; __archeSigns?: Map<string, Signs[]> };
/** The mistakes of library/mistakes, in their order. */
export const mistakes = () =>
  (m.__archeMistakes ??= packed()?.mistakes ?? listDir("library/mistakes").flatMap((f) =>
    f.endsWith(".yaml") ? (parse(readFileSync(path.join(ROOT, "library", "mistakes", f), "utf8")) as { mistakes: RawMistake[] }).mistakes : [],
  ));
/** For each drill, which wrong answers show which mistake. */
function signs() {
  if (m.__archeSigns) return m.__archeSigns;
  const out = new Map<string, Signs[]>();
  for (const { id, signs } of mistakes()) for (const [drill, sign] of Object.entries(signs)) out.set(drill, [...(out.get(drill) ?? []), { of: id, sign: signOf(sign) }]);
  return (m.__archeSigns = out);
}

/** A figure by its name, with the marks for what `caption` says of its colours (lib/said.ts). */
export type Figure = (name: string, caption?: string) => string | null;
export const drillFigure: Figure = (name, caption = "") => {
  const file = path.join(DIR, "figures", `${name}.svg`);
  return existsSync(file) ? marked(readFileSync(file, "utf8"), caption) : null;
};

const FIG = /^!\[([\w-]+)\]\s*$/m;

/** The inside of a margin note: text, and figures on lines of their own. Words in italics at its very beginning are its heading. */
export function noteHtml(text: string, figure: Figure): string {
  // A note may stand inside a paragraph, so it holds no block of its own.
  const flat = (html: string) => html.replace(/<p>/g, '<span class="aside__p">').replace(/<\/p>/g, "</span>");
  return text
    .split(FIG)
    .map((p, i) => (i % 2 ? `<span class="aside__fig">${figure(p, text) ?? `Missing figure: ${escapeHtml(p)}`}</span>` : p.trim() ? flat(md(p.trim())) : ""))
    .join("");
}
/** A note of the teacher, which hangs on no phrase. */
export const teachHtml = (text: string, figure: Figure) => `<span class="aside aside--teach" role="note">${noteHtml(text, figure).replace(/<span class="aside__p"><em>/, '<span class="aside__p"><em class="aside__lead">')}</span>`;

const withFigures = (text: string) =>
  text
    .split(FIG)
    .map((p, i) => (i % 2 ? `<div class="drill__fig">${drillFigure(p) ?? `Missing figure: ${escapeHtml(p)}`}</div>` : p.trim() ? md(p) : ""))
    .join("");

function view(d: RawDrill): DrillView {
  const options = d.lines ?? d.options;
  return {
    id: d.id,
    form: d.form === "tool" ? "choice" : d.form,
    question: withFigures(d.question),
    explanation: withFigures(d.explanation),
    options: options?.map((o) => inline(String(o))),
    notes: d.notes?.map((o) => inline(o)),
    many: d.many,
    brief: !d.lines && !!options && isBrief(options.map(String)),
    rows: d.rows?.map((r) => ({ label: inline(r) })),
    make: d.make,
    answer: keyOf(d.answer),
    ...(d.form === "numbers" && { written: writtenOf(d.answer) }),
    signs: signs().get(d.id),
  };
}

const certificate = (l?: LeanRecord) => (l?.status === "certified" ? [{ declaration: l.declaration ?? "", scope: l.scope ?? "" }] : []);

/** One fixed drill, set. */
export const drillOf = (id: string): DrillView | null => {
  const d = read().drills.get(id);
  return d ? view(d) : null;
};
/** For each family of drills, the readings and statements that ask it. */
export function askers(): Record<string, string> {
  const out: Record<string, string> = {};
  for (const [at, p] of read().piles) for (const i of p.items) if ("family" in i) out[i.family] ??= at.slice(0, at.indexOf("#"));
  return out;
}
/** What a drill may ask for beyond what its owner assumes, by name. */
export const background = () => parse(readFileSync(path.join(DIR, "background.yaml"), "utf8")) as Record<string, { title: string }>;
/** What a drill asks for of that, and how hard its writer thinks it is. */
export const drillMarks = (id: string) => {
  const m = read().drills.get(id)?.marks;
  return { purpose: m?.purpose ?? id, hard: m?.load ?? 2, needs: m?.needs ?? [] };
};
/** Words by which a question leans on its page, as in tools/placement.py. */
const LEANS = /\b(above|earlier|in this section|this proof|the (first|second) proof|as stated|opening example)\b/i;
/** The fixed drills that a reading or statement asks and that can be asked anywhere, and how many it shows. */
export function drillsOf(owner: string): { ids: string[]; shown: number } {
  const { piles, drills } = read();
  const own = [...piles].filter(([at]) => at.startsWith(`${owner}#`)).map(([, p]) => p);
  const ids = own.flatMap((p) => p.items.flatMap((i) => ("use" in i && i.use ? [i.use] : "form" in i && i.id ? [i.id] : [])));
  return {
    ids: [...new Set(ids)].filter((id) => {
      const d = drills.get(id);
      return d && d.form !== "make" && d.form !== "tool" && !LEANS.test(d.question);
    }),
    shown: own.reduce((n, p) => n + (p.show ?? p.items.length), 0),
  };
}

/** A pile, a drill and a family as their files have them, for whoever needs the words and no page. */
export const pileAsWritten = (id: string) => read().piles.get(id);
export const drillAsWritten = (id: string) => read().drills.get(id);
export const familyAsWritten = (name: string) => (families().includes(name) ? rawFamily(name) : undefined);

/** A pile with its fixed drills set. `older` finds an exercise of the older kind; one drill or family that is missing is an error. */
export function pileOf(owner: string, name: string, older: (id: string) => { item: PileItem; lean?: LeanRecord } | null): PileView | null {
  const { piles, drills } = read();
  const p = piles.get(`${owner}#${name}`);
  if (!p) return null;
  const lean: PileView["lean"] = [];
  const items = p.items.map((i): PileItem => {
    if ("family" in i) {
      lean.push(...certificate(rawFamily(i.family).lean));
      return { type: "family", name: i.family };
    }
    if ("check" in i) {
      const c = older(i.check);
      if (!c) throw new Error(`${owner}#${name}: no check ${i.check}`);
      lean.push(...certificate(c.lean));
      return c.item;
    }
    const id = "use" in i && i.use ? i.use : (i as RawDrill).id;
    const d = drills.get(id);
    if (!d) throw new Error(`${owner}#${name}: no drill ${id}`);
    lean.push(...certificate(d.lean));
    return { type: "drill", drill: view(d) };
  });
  return { id: `${owner}#${name}`, title: inline(p.title), show: p.show ?? items.length, note: p.note ?? "", items, lean };
}

type RawFamily = Omit<FamilyView, "name" | "cases" | "options"> & { options?: string[] | string; lean?: LeanRecord };
const rawFamily = (name: string) => parse(readFileSync(path.join(DIR, "families", `${name}.yaml`), "utf8")) as RawFamily;

export const families = () => (existsSync(path.join(DIR, "families")) ? listDir("library/drills/families").flatMap((f) => (f.endsWith(".yaml") ? [f.slice(0, -5)] : [])) : []);

/** Where `options` is a sentence it says how the cases make theirs. */
export function familyOf(name: string): FamilyView {
  const { form, many, draw, question, question_end, world_notes, explanation, options, rows } = rawFamily(name);
  const cases = JSON.parse(readFileSync(path.join(DIR, "banks", `${name}.json`), "utf8")) as FamilyView["cases"];
  return { name, form, many, draw, question, question_end, world_notes, explanation, options: Array.isArray(options) ? options : undefined, rows, cases };
}
