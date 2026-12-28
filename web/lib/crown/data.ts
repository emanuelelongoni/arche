// The crown's data, from the plan. Server only.
import { inquiries, links, pageOf, plan, type Inquiry } from "../inquiries";
import { developments } from "../developments";
import { inline, plainText } from "../render";
import { arcs as arcPages, subjects as subjectPages, turns as atlasPages, written, type Treatise } from "../treatises";
import { layCrown, type Tie } from "./layout";
import { clearing, type CrownIn, type InquiryIn, type PageIn } from "./types";

const g = globalThis as typeof globalThis & { __archeCrown?: CrownIn };

/** For every inquiry, how many readings one of its own rests on, directly or not, on average. */
function heights(all: Inquiry[]): Map<string, number> {
  const needs = new Map<string, string[]>(plan().trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.flatMap((q) => q.readings.map((r) => [`${q.id}/${r.id}`, Object.keys(r.needs)] as const)))));
  const beneath = (reading: string) => {
    const found = new Set([reading]);
    const left = [reading];
    while (left.length) for (const r of needs.get(left.pop()!) ?? []) if (!found.has(r)) found.add(r), left.push(r);
    return found.size - 1;
  };
  const own = new Map(all.map((q) => [q.name, q.members.reduce((s, m) => s + beneath(`${q.name}/${m.handle}`), 0) / Math.max(1, q.members.length)]));
  // For an outline without a single need the plan does not know the height. It gets that of its subject.
  for (const tree of new Set(all.map((q) => q.tree))) {
    const here = all.filter((q) => q.tree === tree);
    const known = here.map((q) => own.get(q.name)!).filter((h) => h > 0).sort((a, b) => a - b);
    for (const q of here) if (!q.designed && !own.get(q.name)) own.set(q.name, known[known.length >> 1] ?? 0);
  }
  return own;
}

function gatherTies(at: Map<string, number>): Tie[] {
  const ties = new Map<string, Tie>();
  for (const t of plan().trees)
    for (const s of t.treatises)
      for (const q of s.inquiries)
        for (const r of q.readings)
          for (const kind of ["needs", "helps", "leads"] as const)
            for (const name of Object.keys(r[kind])) {
              const here = at.get(q.id)!;
              const there = at.get(name.split("/")[0]);
              if (there === undefined || there === here) continue;
              const [from, to] = kind === "leads" ? [here, there] : [there, here];
              const key = `${from}>${to}`;
              const tie = ties.get(key) ?? { from, to, need: false, weight: 0 };
              if (kind === "needs" && !tie.need) (tie.need = true), (tie.weight = 0);
              if (kind === "needs" || !tie.need) tie.weight++;
              ties.set(key, tie);
            }
  return [...ties.values()];
}

const pageIn = (t: Treatise | undefined, dir: string): PageIn | null => (t ? { title: plainText(t.title), question: plainText(t.question), href: `/${dir}/${t.name}` } : null);

export function crownData(): CrownIn {
  if (g.__archeCrown) return g.__archeCrown;
  const { trees, arcs, turns } = plan();
  const all = inquiries();
  const at = new Map(all.map((q, i) => [q.name, i]));
  const high = heights(all);
  const parts = trees.flatMap((t, subject) => t.treatises.map((s) => ({ s, subject })));
  const home = new Map(parts.flatMap(({ s, subject }, part) => s.inquiries.map((q) => [q.id, { subject, part }] as const)));
  const units = all.map((q): InquiryIn => ({
    ...home.get(q.name)!,
    id: q.name,
    title: q.designed || q.chapters.length ? plainText(q.title) : null,
    question: plainText(q.question),
    size: q.members.length,
    height: Math.round(high.get(q.name)! * 10) / 10,
    readings: q.members.map((m) => {
      const page = pageOf(m);
      return { question: (m.dev && developments().get(m.dev)?.title) || plainText(m.question), state: m.dev ? "written" : m.gathered ? "gathered" : "planned", href: page && `/read/${page}` };
    }),
  }));
  const ties = gatherTies(at);
  const subjects = trees.map((t) => ({ id: t.id, title: t.title, about: plainText(t.shape), href: `/plan/${t.id}`, page: pageIn(subjectPages().get(t.id), "subject") }));
  const round = (v: number) => Math.round(v * 1e4) / 1e4;
  const lay = (tall: boolean) => {
    const laid = layCrown({ units, ties, subjects: subjects.length, clearings: subjects.map((s) => clearing(s.title, tall)) });
    return { ...laid, x: laid.x.map(round), y: laid.y.map(round), names: laid.names.map((p) => p && { x: round(p.x), y: round(p.y) }) };
  };
  return (g.__archeCrown = {
    subjects,
    parts: parts.map(({ s }) => ({ id: s.id, title: plainText(s.title), about: plainText(s.about), page: pageIn(written(s.id), "treatise") })),
    inquiries: units,
    links: ties.map((t) => [t.from, t.to, t.weight, t.need ? 1 : 0]),
    ideas: arcs.map((a) => ({ id: a.id, title: plainText(a.title), about: plainText(a.idea), page: pageIn(arcPages().get(a.id), "arc"), steps: a.steps.map(([name, says]) => ({ at: at.get(name)!, says: plainText(says) })) })),
    questions: turns.map((u) => ({ id: u.id, title: plainText(u.title), about: plainText(u.question), page: pageIn(atlasPages().get(u.id), "atlas"), steps: [u.root, ...u.through].map((name) => ({ at: at.get(name)!, says: "" })) })),
    home: lay(false),
    tall: lay(true),
  });
}

/** Why one inquiry leads to another, as HTML, by `from>to`. Only what somebody wrote: most needs are traced from proofs. */
export function whys(): Record<string, string> {
  const said = new Map<string, Set<string>>();
  for (const l of links()) {
    if (!l.from.designed || !l.to.designed) continue;
    const key = `${l.from.name}>${l.to.name}`;
    said.set(key, (said.get(key) ?? new Set()).add(l.reason));
  }
  return Object.fromEntries([...said].map(([key, all]) => [key, inline([...all].join(" ")).replace(/<\/?a\b[^>]*>/g, "").replace(/<span class="katex-mathml">.*?<\/math><\/span>/g, "")]));
}
