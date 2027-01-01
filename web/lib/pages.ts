// What an atom's own page says beyond the atom, written in library/pages. The format is in library/pages/README.md.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { developments, figures, readingOf, type Block, type Section } from "./developments";
import { teachHtml } from "./drills";
import { atomTitle, inline, md } from "./render";
import { ROOT, hasAtom, type LeanRecord } from "./repo";
import { onSite } from "./subjectKeys";

const DIR = path.join(ROOT, "library", "pages");

/** The kinds of neighbour, in the order in which they are shown. */
export const GROUPS = {
  same: "The same, said differently",
  stronger: "More general",
  weaker: "A special case",
  elsewhere: "The same thing in another setting",
  confused: "Easily confused with it",
  next: "What rests on it",
} as const;

export interface RawEntry {
  atom?: string;
  name: string;
  says: string;
  /** In another setting: in what sense it is the same. */
  how?: string;
  /** An atom that says more about it. */
  more?: string;
}
interface Front {
  status?: string;
  /** The reading that leads here, or, for a definition, each reading built around it with the question it answers. */
  reading?: string | { id: string; says: string }[];
  says?: string;
  needs?: string;
  techniques?: RawEntry[];
  neighbours?: Partial<Record<keyof typeof GROUPS, { note?: string; items: RawEntry[] }>>;
}

export interface Entry {
  /** Where its name leads. */
  atom?: string;
  name: string;
  says: string;
  how: string;
  more?: string;
}
export interface PageView {
  /** The statement in plain words, where the atom itself holds more. */
  says: string;
  needs: string;
  blocks: Block[];
  sections: Section[];
  techniques: Entry[];
  neighbours: { title: string; note: string; items: Entry[] }[];
  /** The reading that leads to the atom step by step, linked at the end. */
  reading?: { id: string; title: string };
  /** The readings built around a definition, linked near the top. */
  readings: { id: string; title: string; says: string }[];
  /** The claims that the page makes in its own words, by name. */
  claims: Map<string, { name: string; lean: LeanRecord }>;
  /** Atoms and problems that the page itself names, so that the lists below need not name them again. */
  named: Set<string>;
}

/** The page as its file has it, for whoever needs the words and no page. */
export function pageAsWritten(id: string): { front: Front; source: string } | null {
  const file = path.join(DIR, `${id}.md`);
  if (!hasAtom(id) || !existsSync(file)) return null;
  const m = /^---\n([\s\S]*?)\n---\n([\s\S]*)$/.exec(readFileSync(file, "utf8"));
  if (!m) throw new Error(`library/pages/${id}.md has no front matter`);
  return { front: parse(m[1]) as Front, source: m[2] };
}

export function pageOf(id: string): PageView | null {
  const written = pageAsWritten(id);
  if (!written) return null;
  const { front, source } = written;
  const around = Array.isArray(front.reading) ? front.reading : [];
  const devs = Array.isArray(front.reading) ? around.map((r) => r.id) : front.reading ? [front.reading] : [];
  const { blocks, sections } = readingOf({ id, title: atomTitle(id), source, figuresOf: devs });
  const entry = ({ atom, name, says, how, more }: RawEntry): Entry => ({ atom: atom && hasAtom(atom) ? atom : undefined, name: inline(name), says: inline(says), how: how ? inline(how) : "", more });
  const groups = (Object.keys(GROUPS) as (keyof typeof GROUPS)[]).flatMap((k) => {
    const g = front.neighbours?.[k];
    return g ? [{ title: GROUPS[k], note: g.note ? teachHtml(g.note, figures(devs)) : "", items: g.items.filter((i) => !i.atom || onSite(i.atom)).map(entry) }] : [];
  });
  const dev = typeof front.reading === "string" ? developments().get(front.reading) : undefined;
  const maths = path.join(DIR, `${id}.mathematics.yaml`);
  const claims = existsSync(maths) ? (parse(readFileSync(maths, "utf8")) as { id: string; place: string; lean: LeanRecord }[]) : [];
  // The atoms that a sentence, a table or a claim links to.
  const linked = blocks.flatMap((b) => [...("html" in b ? b.html : "").matchAll(/href="\/atom\/([\w.-]+)"/g)].map((l) => l[1]));
  return {
    says: front.says ? md(front.says) : "",
    needs: front.needs ? inline(front.needs) : "",
    blocks,
    sections,
    techniques: (front.techniques ?? []).map(entry),
    neighbours: groups,
    reading: dev && { id: dev.id, title: inline(dev.title) },
    readings: around.flatMap(({ id: r, says }) => {
      const d = developments().get(r);
      return d ? [{ id: r, title: inline(d.title), says: inline(says) }] : [];
    }),
    claims: new Map(claims.map((c) => [c.id, { name: inline(c.place), lean: c.lean }])),
    named: new Set([...linked, ...groups.flatMap((g) => g.items.flatMap((i) => [i.atom, i.more])), ...blocks.map((b) => (b.type === "problem" ? b.id : undefined))].filter((x) => x !== undefined)),
  };
}
