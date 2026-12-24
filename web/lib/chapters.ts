// The index of a source as chapters: our description of each entry and our atoms for it. The index
// also records how the source prints a thing; nothing of that is read here.
import garden from "../data/garden.json";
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
  /** Its address: /library/<name>. */
  name: string;
  /** Its tree in the plan. */
  tree: string;
  title: string;
  chapters: Chapter[];
}

const g = globalThis as typeof globalThis & { __archeShelves?: Map<string, Shelf> };

export const entryName = (kind: string) => ({ result: "Result", example: "Example", remark: "Remark", exercise: "Exercise" })[kind] ?? kind;

export function shelves(): Map<string, Shelf> {
  if (g.__archeShelves) return g.__archeShelves;
  const out = new Map<string, Shelf>();
  for (const t of garden.shelves) {
    const dir = `library/index/${t.index}`;
    const edition = JSON.parse(readText(dir, "edition.json")) as { chapters: Record<string, { title: string; heading?: string }> };
    const chapters = listDir(dir).flatMap((f) => {
      const key = /^chapter-(\w+)\.json$/.exec(f)?.[1];
      if (!key) return [];
      const raw = JSON.parse(readText(dir, f)) as { entries: Entry[] };
      return [{ key, title: edition.chapters[key]?.title ?? key, entries: raw.entries.map((e) => ({ id: e.id, kind: e.kind, about: e.about, atoms: e.atoms.filter(hasAtom) })) }];
    });
    out.set(t.name, { name: t.name, tree: t.tree, title: t.title, chapters });
  }
  return (g.__archeShelves = out);
}

/** Entries that name an atom, with their chapters. */
export function entriesOf(atom: string): { shelf: Shelf; chapter: Chapter; entry: Entry }[] {
  return [...shelves().values()].flatMap((shelf) => shelf.chapters.flatMap((chapter) => chapter.entries.flatMap((entry) => (entry.atoms.includes(atom) ? [{ shelf, chapter, entry }] : []))));
}
