// The index of a source as chapters: our description of each entry and our atoms for it. The index
// also records how the source prints a thing; nothing of that is read here.
import transcription from "../data/inquiries.json";
import { hasAtom, listDir, readText } from "./repo";

export interface Entry {
  /** The unit's name, such as R.x4.18.a. */
  id: string;
  kind: string;
  /** Our description, as text with mathematics. */
  about: string;
  atoms: string[];
}
export interface Chapter {
  /** 1 to 7, A, B or F. */
  key: string;
  title: string;
  entries: Entry[];
}
/** The chapters of one subject. */
export interface Shelf {
  tree: string;
  title: string;
  /** Whose order the chapters follow. */
  order: string;
  chapters: Chapter[];
}

const g = globalThis as typeof globalThis & { __archeShelves?: Map<string, Shelf> };

export const entryName = (kind: string) => ({ result: "Result", example: "Example", remark: "Remark", exercise: "Exercise" })[kind] ?? kind;

export const chapterName = (c: Chapter) => (/^\d+$/.test(c.key) ? `Chapter ${c.key}` : c.key === "F" ? "Front and back matter" : `Appendix ${c.key}`);

export function shelves(): Map<string, Shelf> {
  if (g.__archeShelves) return g.__archeShelves;
  const out = new Map<string, Shelf>();
  for (const t of transcription.trees) {
    if (!("chapters" in t) || !t.chapters) continue;
    const dir = `library/index/${t.chapters.index}`;
    const edition = JSON.parse(readText(dir, "edition.json")) as { chapters: Record<string, { title: string; heading?: string }> };
    const chapters = listDir(dir).flatMap((f) => {
      const key = /^chapter-(\w+)\.json$/.exec(f)?.[1];
      if (!key) return [];
      const raw = JSON.parse(readText(dir, f)) as { entries: Entry[] };
      return [{ key, title: edition.chapters[key]?.title ?? key, entries: raw.entries.map((e) => ({ id: e.id, kind: e.kind, about: e.about, atoms: e.atoms.filter(hasAtom) })) }];
    });
    out.set(t.name, { tree: t.name, title: t.title, order: t.chapters.order, chapters });
  }
  return (g.__archeShelves = out);
}

const units = new Map<string, string[]>();
/** The atoms a name in a map stands for: an atom, or a unit of an index. */
export function resolve(name: string): string[] {
  if (hasAtom(name)) return [name];
  if (!units.size) for (const s of shelves().values()) for (const c of s.chapters) for (const e of c.entries) units.set(e.id, e.atoms);
  return units.get(name) ?? [];
}

/** Entries that name an atom, with their chapters. */
export function entriesOf(atom: string): { shelf: Shelf; chapter: Chapter; entry: Entry }[] {
  return [...shelves().values()].flatMap((shelf) => shelf.chapters.flatMap((chapter) => chapter.entries.flatMap((entry) => (entry.atoms.includes(atom) ? [{ shelf, chapter, entry }] : []))));
}
