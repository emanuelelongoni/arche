// The plan of levels, as data: docs/proposals/levels. It alone says which trees, treatises, inquiries and
// readings there are, and in what order. No imports of ours, so that the scripts read it with the same code.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { parse as written } from "../inquiry/parse.js";
import { treeOnSite } from "./subjectKeys.ts";

export type Role = "spine" | "tangent" | "bridge";
/** What is linked to, with the reason. */
export type Links = Record<string, string>;
/** An atom still to be written. */
export interface Lack {
  kind: string;
  what: string;
  why: string;
}
export interface PlanReading {
  id: string;
  question: string;
  role: Role;
  /** The written reading, by its name in library/developments. Left out while it is not in this copy of the library. */
  exists?: string;
  /** Its statements. */
  atoms: string[];
  /** Links go to readings, as `inquiry/reading`. An undesigned reading has only needs, traced from the proofs. */
  needs: Links;
  helps: Links;
  leads: Links;
  shows: string[];
  missing: Lack[];
  // Only when the inquiry is designed.
  answer?: string;
  opening?: string;
  /** What one can do after it. */
  able: string[];
}
export interface PlanInquiry {
  id: string;
  /** Designed in full, or only an outline. */
  designed: boolean;
  /** A short name. Only an inquiry that is designed or written has one. */
  title?: string;
  question: string;
  answer?: string;
  readings: PlanReading[];
  missing: Lack[];
  /** The chapters of its text, when it is written: library/inquiries/<id>/text.md. */
  chapters: { title: string; ask: string }[];
}
export interface PlanTreatise {
  id: string;
  title: string;
  about: string;
  inquiries: PlanInquiry[];
}
export interface PlanTree {
  id: string;
  title: string;
  shape: string;
  treatises: PlanTreatise[];
}
export interface Plan {
  trees: PlanTree[];
  arcs: { id: string; title: string; idea: string; steps: [inquiry: string, what: string][] }[];
  turns: { id: string; title: string; question: string; root: string; through: string[] }[];
}

const PLACE = ["docs", "proposals", "levels"];
export const hasPlan = (root: string) => existsSync(path.join(root, ...PLACE));

type Raw = Record<string, any>;

export function readPlan(root: string): Plan {
  const file = (...at: string[]) => parse(readFileSync(path.join(root, ...PLACE, ...at), "utf8")) as Raw;
  const files = (dir: string) => readdirSync(path.join(root, ...PLACE, dir)).filter((f) => f.endsWith(".yaml")).sort();
  const designs = new Map(files("designs").map((f) => [f.slice(0, -5), file("designs", f)]));
  const all = files("units").map((f) => file("units", f));
  // Nothing leads to an inquiry of a tree that is not on the site (lib/subjectKeys.ts).
  const away = new Set<string>(all.filter((t) => !treeOnSite(t.id)).flatMap((t) => t.treatises.flatMap((s: Raw) => s.inquiries.map((q: Raw) => q.id))));
  const kept = (links: Links = {}): Links => Object.fromEntries(Object.entries(links).filter(([to]) => !away.has(to.split("/")[0])));
  const traced = file("order.yaml") as Record<string, Links>;
  const reading = (inquiry: string, designed: boolean, r: Raw): PlanReading => ({
    id: r.id,
    question: r.question,
    role: r.role,
    exists: r.exists && existsSync(path.join(root, "library", "developments", `${r.exists}.md`)) ? r.exists : undefined,
    atoms: r.atoms ?? [],
    needs: kept(designed ? r.needs : traced[`${inquiry}/${r.id}`]),
    helps: kept(r.helps),
    leads: kept(r.leads),
    shows: (Object.values(r.shows ?? {}) as string[][]).flat(),
    missing: r.missing ?? [],
    answer: r.answer,
    opening: r.opening,
    able: r.able ?? [],
  });
  const inquiry = (place: Raw): PlanInquiry => {
    const design = designs.get(place.id);
    const q = design ?? place;
    const at = path.join(root, "library/inquiries", place.id, "text.md");
    const text = existsSync(at) ? written(readFileSync(at, "utf8")) : null;
    return { id: place.id, designed: !!design, title: text?.title ?? design?.title, question: text?.question ?? q.question, answer: design?.answer, readings: (q.readings ?? []).map((r: Raw) => reading(place.id, !!design, r)), missing: q.missing ?? [], chapters: text?.chapters.map(({ title, ask }) => ({ title, ask })) ?? [] };
  };
  const { arcs, turns } = file("arcs.yaml");
  return {
    trees: all
      .filter((t) => treeOnSite(t.id))
      .map((t) => ({ id: t.id, title: t.title, shape: t.shape, treatises: t.treatises.map((s: Raw) => ({ id: s.id, title: s.title, about: s.about, inquiries: s.inquiries.map(inquiry) })) })),
    arcs: arcs.map((a: Raw) => ({ id: a.id, title: a.title, idea: a.idea, steps: a.steps.map((s: Raw) => Object.entries(kept(s))[0]).filter(Boolean) })),
    turns: turns.map((u: Raw) => ({ id: u.id, title: u.title, question: u.question, root: u.root, through: u.through.filter((q: string) => !away.has(q)) })),
  };
}
