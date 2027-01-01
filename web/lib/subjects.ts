// The whole library by subject: each subject has families, which are the clusters of the catalogue.
import names from "../data/subjects.json";
import { familyIds, loadAtom, readText } from "./repo";

export interface Family {
  /** The cluster, which is also its address: /family/<name>. */
  name: string;
  title: string;
}
export interface Subject {
  key: string;
  title: string;
  families: Family[];
}

const titles: Record<string, string> = names.families;
const under: Record<string, string> = names.under;

/** The name written for a family in data/subjects.json, or else one made from the cluster's own. */
export function familyTitle(cluster: string): string {
  if (titles[cluster]) return titles[cluster];
  const [first, ...rest] = cluster.split("-");
  const words = (rest.length && names.subjects.some((s) => s.key === first) ? rest : [first, ...rest]).join(" ");
  return words[0].toUpperCase() + words.slice(1);
}

/** The subject of an atom, told from its id, for a server without the library beside it. */
export function subjectOf(id: string): { key: string; title: string } {
  const head = id.split(".")[0];
  const key = under[head] ?? head;
  return names.subjects.find((s) => s.key === key) ?? { key, title: familyTitle(key) };
}

let all: Subject[] | undefined;
/** Read when the pages are made; a server without the library beside it does not call this. */
export function subjects(): Subject[] {
  if (all) return all;
  const found = new Map<string, Family[]>();
  for (const name of familyIds().keys()) {
    const head = (JSON.parse(readText("library/clusters", `${name}.json`)) as { id: string }).id.split(".")[0];
    const key = under[head] ?? head;
    found.set(key, [...(found.get(key) ?? []), { name, title: familyTitle(name) }]);
  }
  const known = names.subjects.map((s) => s.key);
  const rest = [...found.keys()].filter((k) => !known.includes(k)).map((key) => ({ key, title: familyTitle(key) }));
  return (all = [...names.subjects, ...rest].flatMap((s) => {
    const families = found.get(s.key)?.sort((a, b) => a.title.localeCompare(b.title, "en"));
    return families ? [{ ...s, families }] : [];
  }));
}

let home: Map<string, Subject> | undefined;
/** The subject a cluster belongs to. */
export function subjectOfFamily(cluster: string): Subject {
  home ??= new Map(subjects().flatMap((s) => s.families.map((f) => [f.name, s])));
  return home.get(cluster)!;
}

const MAIN = new Set(["definition", "object", "construction", "representation", "statement", "technique"]);

/** What a family holds, each part in an order in which nothing stands before what it needs from the same family. */
export function membersOf(name: string) {
  const ids = [...(familyIds().get(name) ?? [])];
  const here = new Set(ids);
  const at = (id: string) => loadAtom(id)?.source?.first ?? 0;
  const path = (id: string) => loadAtom(id)?.source?.path ?? "";
  ids.sort((a, b) => path(a).localeCompare(path(b)) || at(a) - at(b) || a.localeCompare(b));
  const order: string[] = [];
  const seen = new Set<string>();
  const visit = (id: string) => {
    if (seen.has(id)) return;
    seen.add(id);
    for (const r of loadAtom(id)?.requires ?? []) if (r && here.has(r.atom)) visit(r.atom);
    order.push(id);
  };
  ids.forEach(visit);
  const of = (fits: (kind: string) => boolean) => order.filter((id) => fits(loadAtom(id)?.kind ?? ""));
  return { main: of((k) => MAIN.has(k)), examples: of((k) => k === "example"), falseClaims: of((k) => k === "refuted-claim"), problems: of((k) => k === "problem") };
}
