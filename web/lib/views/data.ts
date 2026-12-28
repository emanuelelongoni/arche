// What each view shows, from the plan, the pages above the readings and the atoms. Server only.
import { developments } from "../developments";
import { inquiries, plan } from "../inquiries";
import type { PlanReading } from "../plan";
import { plainText, plainTitle } from "../render";
import { atomTexts, hasAtom, loadAtom, type Atom } from "../repo";
import { familyTitle, subjectOfFamily } from "../subjects";
import { arcs, subjects as subjectPages, treatises, turns, type Treatise } from "../treatises";
import { covers } from "./order";
import type { ClothIn, Item, OrderIn, Tie, ViewName } from "./types";

const one = (s: string) => plainText(s).replace(/\s+/g, " ").replaceAll("->", "→").trim();
const trees = () => plan().trees.map((t) => ({ id: t.id, title: plainText(t.title) }));

/** The written readings, and what each needs, also through readings that are not written yet. */
function readings(): { items: Item[]; needs: Set<number>[]; at: Map<string, number> } {
  const all = new Map<string, { r: PlanReading; subject: number }>(plan().trees.flatMap((t, subject) => t.treatises.flatMap((s) => s.inquiries.flatMap((q) => q.readings.map((r) => [`${q.id}/${r.id}`, { r, subject }] as const)))));
  const written = [...all].filter(([, { r }]) => r.exists && developments().has(r.exists));
  const at = new Map(written.map(([name], i) => [name, i]));
  const known = new Map<string, Set<number>>();
  const below = (name: string): Set<number> => {
    const had = known.get(name);
    if (had) return had;
    const found = new Set<number>();
    known.set(name, found);
    for (const need of Object.keys(all.get(name)!.r.needs)) {
      if (!all.has(need)) continue;
      if (at.has(need)) found.add(at.get(need)!);
      for (const i of below(need)) found.add(i);
    }
    return found;
  };
  return {
    items: written.map(([, { r, subject }]) => ({ id: r.exists!, title: one(developments().get(r.exists!)!.title), subject, href: `/read/${r.exists}` })),
    needs: written.map(([name]) => below(name)),
    at,
  };
}

function restsOn(): OrderIn {
  const { items, needs } = readings();
  return { subjects: trees(), items, ties: covers(needs).flatMap((below, i) => below.map((j): Tie => [i, j])) };
}

function isMadeOf(): OrderIn {
  const subjects = trees();
  const items: Item[] = [];
  const ties: [number, string][] = [];
  const at = new Map<string, number>();
  const put = (key: string, item: Item, below: string[]) => {
    at.set(key, items.length);
    for (const b of new Set(below)) ties.push([items.length, b]);
    items.push(item);
  };
  const linked = (t: Treatise) => [t.opening, ...t.sections.map((s) => s.html)].flatMap((html) => [...html.matchAll(/href="\/read\/([^"#]+)/g)].map((m) => `r ${m[1]}`));
  const page = (t: Treatise, floor: number, dir: string, subject: number, below: string[]) =>
    put(`${dir} ${t.name}`, { id: `/${dir}/${t.name}`, title: plainText(t.title), note: plainText(t.question), subject, floor, href: `/${dir}/${t.name}` }, [...below, ...linked(t)]);
  const place = (id: string) => subjects.findIndex((s) => s.id === id);
  for (const t of turns().values()) {
    const turn = plan().turns.find((u) => u.id === t.name);
    page(t, 0, "atlas", -1, turn ? [turn.root, ...turn.through].map((q) => `q ${q}`) : []);
  }
  for (const t of arcs().values()) page(t, 1, "arc", -1, plan().arcs.find((a) => a.id === t.name)?.steps.map(([q]) => `q ${q}`) ?? []);
  for (const t of subjectPages().values()) page(t, 2, "subject", place(t.name), [...treatises().values()].filter((x) => x.tree === t.name).map((x) => `treatise ${x.name}`));
  for (const t of treatises().values())
    page(t, 3, "treatise", place(t.tree), plan().trees.flatMap((x) => x.treatises).find((s) => s.id === t.plan)?.inquiries.map((q) => `q ${q.id}`) ?? []);
  for (const q of inquiries()) {
    const written = q.members.flatMap((m) => (m.dev ? [`r ${m.dev}`] : []));
    if (written.length) put(`q ${q.name}`, { id: q.name, title: plainText(q.title), note: plainText(q.question), subject: place(q.tree), floor: 4, href: `/inquiry/${q.name}` }, written);
  }
  for (const r of readings().items) put(`r ${r.id}`, { ...r, floor: 5 }, []);
  return { subjects, items, ties: ties.flatMap(([a, b]): Tie[] => (at.has(b) ? [[a, at.get(b)!]] : [])) };
}

/** The statement a proof, solution or witness belongs to; anything else is itself. */
function home(id: string): string | null {
  let a = loadAtom(id);
  for (let steps = 0; a && steps < 5; steps++) {
    const of: string | undefined = a.kind === "proof" ? a.proves : a.kind === "solution" ? a.solves : a.kind === "witness" ? a.refutes : undefined;
    if (!of || !hasAtom(of)) break;
    a = loadAtom(of);
  }
  return a?.id ?? null;
}

/** The atoms whose text has these words. Reading them all as YAML would take a minute. */
function* having(words: RegExp): Generator<Atom> {
  for (const [id, text] of atomTexts()) {
    if (!words.test(text)) continue;
    const a = loadAtom(id);
    if (a) yield a;
  }
}

/** Statements by index, with their subjects. */
function shelf() {
  const subjects: OrderIn["subjects"] = [];
  const at = new Map<string, number>();
  const ids: string[] = [];
  return {
    subjects,
    ids,
    subject(id: string) {
      const { key, title } = subjectOfFamily(loadAtom(id)!.cluster);
      const i = subjects.findIndex((s) => s.id === key);
      return i < 0 ? subjects.push({ id: key, title }) - 1 : i;
    },
    put(id: string) {
      if (!at.has(id)) at.set(id, ids.push(id) - 1);
      return at.get(id)!;
    },
  };
}
const nameOf = (id: string) => plainTitle(id).replace(/\s+/g, " ").trim();

/** The order that a relation between atoms gives. `turned` relations are written at the lower end. */
function related(straight: string, turned?: string): OrderIn {
  const s = shelf();
  const ties: Tie[] = [];
  const seen = new Set<string>();
  for (const a of having(new RegExp(`relation: (${straight}${turned ? `|${turned}` : ""})\\b`)))
    for (const r of a.relations ?? []) {
      if (r.relation !== straight && r.relation !== turned) continue;
      const [x, y] = [home(a.id), hasAtom(r.target) ? home(r.target) : null];
      if (!x || !y || x === y) continue;
      const [above, below] = r.relation === straight ? [x, y] : [y, x];
      // Often both ends say it. Where each claims to be above the other, the first stands.
      if (seen.has(`${above} ${below}`) || (turned && seen.has(`${below} ${above}`))) continue;
      seen.add(`${above} ${below}`);
      ties.push([s.put(above), s.put(below), one(r.reason ?? "")]);
    }
  return { items: s.ids.map((id) => ({ id, title: nameOf(id), subject: s.subject(id), note: familyTitle(loadAtom(id)!.cluster), href: `/atom/${id}` })), subjects: s.subjects, ties };
}

/** An idea with fewer theorems than this says nothing about where it is at home. */
const FEW = 4;
function isProvedBy(): ClothIn {
  const s = shelf();
  const by = new Map<string, Set<string>>();
  for (const a of having(/^techniques:/m)) {
    const of = home(a.id);
    // Exercises on an idea are no news about it.
    if (!of || /^(x\.)?tech\./.test(of)) continue;
    for (const t of a.techniques ?? []) if (hasAtom(t.atom)) by.set(t.atom, (by.get(t.atom) ?? new Set()).add(of));
  }
  const ideas = [...by].flatMap(([id, all]) => {
    if (all.size < FEW) return [];
    const parts = Map.groupBy(all, (x) => s.subject(x));
    return [{ id, title: nameOf(id), gist: one(loadAtom(id)!.gist ?? ""), href: `/atom/${id}`, by: [...parts].sort((a, b) => b[1].length - a[1].length).map(([k, l]): [number, number[]] => [k, l.map(s.put)]) }];
  });
  ideas.sort((a, b) => b.by.length - a.by.length || by.get(b.id)!.size - by.get(a.id)!.size);
  return { subjects: s.subjects, statements: s.ids.map((id) => ({ id, title: nameOf(id) })), ideas };
}

export function viewData(view: ViewName): OrderIn | ClothIn {
  switch (view) {
    case "rests-on":
      return restsOn();
    case "throws-light-on":
      return related("illuminates");
    case "is-a-case-of":
      return related("generalises", "specialises");
    case "is-made-of":
      return isMadeOf();
    case "is-proved-by":
      return isProvedBy();
  }
}
