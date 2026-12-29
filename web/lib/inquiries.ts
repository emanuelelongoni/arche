// The inquiries and their readings, from the plan.
import { readFileSync } from "node:fs";
import path from "node:path";
import { developments } from "./developments";
import { gather, type Gathered } from "./gather";
import { hasPlan, readPlan, type Lack, type Links, type Plan, type PlanTree, type Role } from "./plan";
import { hasAtom, PACK, ROOT } from "./repo";

export type { Role } from "./plan";

export interface Member {
  /** Its name within the inquiry. */
  handle: string;
  /** The question of the plan, as Markdown. */
  question: string;
  role: Role;
  /** The development, when it is written. */
  dev: string | null;
  /** Its atoms, when its inquiry is designed, it is not written and they are in the library. */
  gathered: Gathered | null;
  /** The statements the plan gives it. */
  atoms: string[];
  missing: Lack[];
  leads: Links;
}
export interface Edge {
  from: string;
  to: string;
  /** It helps, and one can do without it. */
  optional: boolean;
  reason: string;
}
export interface Inquiry {
  tree: string;
  name: string;
  /** Designed in full. The others are outlines: questions and statements, not yet thought through. */
  designed: boolean;
  /** Its short name if it is designed or written, or else its question. */
  title: string;
  question: string;
  answer: string;
  members: Member[];
  edges: Edge[];
  missing: Lack[];
  /** The chapters of its text, when it is written (lib/written.ts). */
  chapters: { title: string; ask: string }[];
}

const g = globalThis as typeof globalThis & { __archePlan?: Plan; __archeInquiries?: Inquiry[]; __archeLinks?: Link[] };

export const plan = (): Plan => (g.__archePlan ??= hasPlan(ROOT) ? readPlan(ROOT) : (JSON.parse(readFileSync(path.join(PACK, "plan.json"), "utf8")) as Plan));

/** The address of a reading that is not written. When it is written, the address leads on: see next.config.ts. */
const planned = (inquiry: string, reading: string) => `${inquiry}.${reading}`;

/** Every inquiry of the plan, tree by tree. */
export function inquiries(): Inquiry[] {
  if (g.__archeInquiries) return g.__archeInquiries;
  const devs = developments();
  return (g.__archeInquiries = plan().trees.flatMap((t) =>
    t.treatises.flatMap((s) =>
      s.inquiries.map((q): Inquiry => {
        const own = (links: Links, to: string, optional: boolean) =>
          Object.entries(links).flatMap(([at, reason]) => (at.startsWith(`${q.id}/`) ? [{ from: at.slice(q.id.length + 1), to, optional, reason }] : []));
        return {
          tree: t.id,
          name: q.id,
          designed: q.designed,
          title: q.title ?? q.question,
          question: q.question,
          answer: q.answer ?? "",
          missing: q.missing,
          chapters: q.chapters,
          edges: q.readings.flatMap((r) => [...own(r.needs, r.id, false), ...own(r.helps, r.id, true)]),
          members: q.readings.map((r) => {
            const dev = r.exists && devs.has(r.exists) ? r.exists : null;
            return { handle: r.id, question: r.question, role: r.role, dev, gathered: dev || !q.designed ? null : gather(planned(q.id, r.id), r), atoms: r.atoms, missing: r.missing, leads: r.leads };
          }),
        };
      }),
    ),
  ));
}

export const inquiry = (name: string) => inquiries().find((q) => q.name === name);

/** Those that are designed, and their trees. */
export const designed = () => inquiries().filter((q) => q.designed);
export const trees = (): PlanTree[] => plan().trees.filter((t) => designed().some((q) => q.tree === t.id));

/** The page of a member: the development, or its atoms. A planned one has none. */
export const pageOf = (m: Member) => m.dev ?? m.gathered?.id ?? null;

/** Gathered developments by the ids they have. */
export function gathered(): Map<string, Gathered> {
  return new Map(designed().flatMap((q) => q.members.flatMap((m) => (m.gathered ? [[m.gathered.id, m.gathered] as const] : []))));
}

/** A link from a reading of one inquiry to a reading of another, with its reason as Markdown. */
export interface Link {
  /** Where one is first, and where one goes. */
  from: Inquiry;
  start: Member;
  to: Inquiry;
  end: Member;
  /** `need`: the second cannot be read without the first. `help`: it is easier after it. `lead`: the first ends by pointing to the second. */
  kind: "need" | "help" | "lead";
  reason: string;
}
/** A design may name an atom by its bare id. The reader sees its title, as a link. */
const spelled = (reason: string) => reason.replace(/\[\[[^\]]*\]\]|\b[a-z]+(?:\.[a-z0-9-]+){2,}\b/g, (w) => (w.startsWith("[[") || !hasAtom(w) ? w : `[[${w}]]`));
/** All links of designed inquiries with others. The order of the outlines is only traced from proofs, and its reasons are not for reading. */
export function links(): Link[] {
  if (g.__archeLinks) return g.__archeLinks;
  const at = new Map<string, { q: Inquiry; m: Member }>(inquiries().flatMap((q) => q.members.map((m) => [`${q.name}/${m.handle}`, { q, m }] as const)));
  const out: Link[] = [];
  for (const t of plan().trees)
    for (const s of t.treatises)
      for (const p of s.inquiries)
        for (const r of p.designed ? p.readings : []) {
          const here = at.get(`${p.id}/${r.id}`)!;
          const add = (some: Links, kind: Link["kind"]) => {
            for (const [name, reason] of Object.entries(some)) {
              const there = at.get(name);
              if (!there || there.q === here.q) continue;
              const [a, b] = kind === "lead" ? [here, there] : [there, here];
              out.push({ from: a.q, start: a.m, to: b.q, end: b.m, kind, reason: spelled(reason) });
            }
          };
          add(r.needs, "need");
          add(r.helps, "help");
          add(r.leads, "lead");
        }
  return (g.__archeLinks = out);
}

export function placeOf(page: string): { inquiry: Inquiry; member: Member } | null {
  for (const inquiry of designed()) {
    const member = inquiry.members.find((m) => pageOf(m) === page);
    if (member) return { inquiry, member };
  }
  return null;
}

/** Members in an order in which each comes after what it needs, keeping the plan's order otherwise. */
export function inOrder(q: Inquiry): Member[] {
  const left = [...q.members];
  const out: Member[] = [];
  const placed = new Set<string>();
  while (left.length) {
    const i = Math.max(0, left.findIndex((m) => q.edges.every((e) => e.optional || e.to !== m.handle || placed.has(e.from))));
    const [m] = left.splice(i, 1);
    out.push(m);
    placed.add(m.handle);
  }
  return out;
}

/** What follows a development: along the spine, off it, and in other inquiries. */
export function nextOf(q: Inquiry, handle: string): { spine: Member[]; side: Member[]; leads: Link[]; from: Link[]; used: Link[] } {
  const to = q.edges.filter((e) => e.from === handle && !e.optional).map((e) => e.to);
  const after = q.members.filter((m) => to.includes(m.handle));
  let spine = after.filter((m) => m.role === "spine");
  if (!spine.length && q.members.find((m) => m.handle === handle)?.role === "spine") {
    // No edge upward on the spine: the next one in the spine's own order.
    const order = inOrder(q).filter((m) => m.role === "spine");
    spine = order.slice(order.findIndex((m) => m.handle === handle) + 1).slice(0, 1);
  }
  // A link is stored at one end and shown at both. The other ends of these are shown only once they are written.
  const all = links();
  const leads = all.filter((l) => l.kind === "lead" && l.from === q && l.start.handle === handle);
  const said = new Set(leads.map((l) => l.end));
  const once = (some: Link[], end: "start" | "end") => some.filter((l, i) => l[end].dev && !said.has(l[end]) && some.findIndex((x) => x[end] === l[end]) === i);
  const used = once(all.filter((l) => l.kind !== "lead" && l.from === q && l.start.handle === handle), "end");
  used.forEach((l) => said.add(l.end));
  const from = once(all.filter((l) => l.kind === "lead" && l.to === q && l.end.handle === handle), "start");
  return { spine, side: after.filter((m) => m.role !== "spine"), leads, from, used };
}
