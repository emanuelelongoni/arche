import { plainText } from "../../render";
import { atomHead, kindName, titled } from "../../repo";
import { listed } from "../../subjectKeys";
import { familyTitle, subjectOf } from "../../subjects";
import type { FilmData, FilmPart, FilmRow } from "../data";

const EACH = 400;
const flat = (s: string) => plainText(s).replace(/\s+/g, " ").trim();
/** A family whose name is only a short form. */
const NAMES: Record<string, string> = { Tech: "Techniques" };
const named = (s: string) => NAMES[s] ?? s;

/** Every entry with a title, but for exercises and false claims that are not questions: the largest subject first, then by family and title. */
export function film() {
  const subjects = new Map<string, Map<string, { id: string; kind: string; title: string; gist: string }[]>>();
  for (const { id, kind } of titled()) {
    if (id.startsWith("x.") || !listed(id.split(".")[0]) || kind === "problem" || kind === "solution") continue;
    const head = atomHead(id);
    if (!head?.title) continue;
    // Some false claims have a false title and others the truth. In tiny print nobody could tell, so only those that ask are shown.
    if (kind === "refuted-claim" && !head.title.trim().endsWith("?")) continue;
    const [s, f] = [named(subjectOf(id).title), named(familyTitle(head.cluster))];
    const families = subjects.get(s) ?? subjects.set(s, new Map()).get(s)!;
    (families.get(f) ?? families.set(f, []).get(f)!).push({ id, kind: kindName(kind), title: flat(head.title), gist: flat(head.gist ?? "") });
  }
  const size = (f: Map<string, unknown[]>) => [...f.values()].reduce((n, l) => n + l.length, 0);
  const rows: FilmRow[] = [];
  const all: FilmPart = [];
  for (const [s, families] of [...subjects].sort((a, b) => size(b[1]) - size(a[1]) || a[0].localeCompare(b[0], "en"))) {
    rows.push([0, s]);
    for (const [f, list] of [...families].sort((a, b) => a[0].localeCompare(b[0], "en"))) {
      rows.push([1, f]);
      for (const e of list.sort((a, b) => a.title.localeCompare(b.title, "en") || (a.id < b.id ? -1 : 1))) {
        rows.push(e.title);
        all.push([e.id, e.kind, e.gist]);
      }
    }
  }
  const files: Record<string, FilmData | FilmPart> = { film: { rows, each: EACH } };
  for (let i = 0; i * EACH < all.length; i++) files[`film-${i}`] = all.slice(i * EACH, (i + 1) * EACH);
  return files;
}
