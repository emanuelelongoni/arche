// The pages of false claims: one for each subject, and one for each family where a subject has too many for a page.
import { turned, type Turn } from "./false";
import { loadAtom } from "./repo";
import { membersOf, subjects, type Subject } from "./subjects";
import { inOrder } from "./themes";

/** So many claims fit on one page. */
const MANY = 250;

export interface FamilyOfClaims {
  name: string;
  title: string;
  /** The theorems of the family with what comes from them, in the order of the family. */
  theorems: { id: string; turns: Turn[] }[];
  /** The claims that come from no one theorem. */
  others: string[];
}
export interface ClaimPage {
  name: string;
  title: string;
  /** The page above it, for a family. */
  of?: { name: string; title: string };
  families: FamilyOfClaims[];
  /** The pages of its families, where they have pages of their own. */
  parts: { name: string; title: string }[];
}

let made: Map<string, ClaimPage> | undefined;
/** By their addresses. Read when the site is built. */
export function claimPages(): Map<string, ClaimPage> {
  if (made) return made;
  made = new Map();
  const come = new Set([...turned().values()].flatMap((l) => l.map((t) => t.claim)));
  const theorems = new Map<string, string[]>();
  for (const id of turned().keys()) {
    const cluster = loadAtom(id)!.cluster;
    theorems.set(cluster, [...(theorems.get(cluster) ?? []), id]);
  }
  const familiesOf = (s: Subject): FamilyOfClaims[] =>
    inOrder(s.families).flatMap(({ name, title }) => {
      const { main, falseClaims } = membersOf(name);
      const own = new Set(theorems.get(name));
      const f = { name, title, theorems: main.filter((id) => own.has(id)).map((id) => ({ id, turns: turned().get(id)! })), others: falseClaims.filter((id) => !come.has(id)) };
      return f.theorems.length + f.others.length ? [f] : [];
    });
  for (const s of subjects()) {
    const families = familiesOf(s);
    if (!families.length) continue;
    const page = { name: s.key, title: s.title };
    if (families.reduce((n, f) => n + f.others.length + f.theorems.length, 0) <= MANY) made.set(s.key, { ...page, families, parts: [] });
    else {
      made.set(s.key, { ...page, families: [], parts: families.map(({ name, title }) => ({ name, title })) });
      for (const f of families) if (f.name !== s.key) made.set(f.name, { name: f.name, title: f.title, of: page, families: [f], parts: [] });
    }
  }
  return made;
}
