import transcription from "../data/inquiries.json";
import { developments } from "./developments";
import { gather, needsOf, type Gathered } from "./gather";
import { parseMap, parseMeetings, type Edge, type ParsedMap, type Role } from "./maps";
import { readText } from "./repo";

export type { Role } from "./maps";

export interface Member {
  handle: string;
  /** The question in the map, as Markdown. */
  question: string;
  role: Role;
  /** The development, when it is written. */
  dev: string | null;
  /** Its atoms, when it is not written and they are in the library. */
  gathered: Gathered | null;
}
export interface Place {
  wide: [number, number];
  tall: [number, number];
}
export interface Inquiry extends Pick<ParsedMap, "fullQuestion" | "answer" | "edges"> {
  tree: string;
  name: string;
  title: string;
  question: string;
  place: Place | null;
  members: Member[];
}
export interface Tree {
  name: string;
  title: string;
  /** Whether it has pages by chapter. */
  chapters: boolean;
}

export const trees: Tree[] = transcription.trees.map((t) => ({ name: t.name, title: t.title, chapters: "chapters" in t && !!t.chapters }));

const g = globalThis as typeof globalThis & { __archeInquiries?: Inquiry[]; __archeMaps?: Map<string, ParsedMap>; __archeAcross?: Across[] };

const maps = () => (g.__archeMaps ??= new Map(transcription.inquiries.map((t) => [t.name, parseMap(readText(t.map))])));

export function inquiries(): Inquiry[] {
  if (g.__archeInquiries) return g.__archeInquiries;
  const devs = developments();
  return (g.__archeInquiries = transcription.inquiries.map((t) => {
    const { members, asked, edges, fullQuestion, answer } = maps().get(t.name)!;
    const written = t.written as Record<string, string | undefined>;
    return {
      tree: t.tree,
      name: t.name,
      title: t.title,
      question: t.question,
      place: (t as { place?: unknown }).place ? (t.place as Place) : null,
      edges,
      fullQuestion,
      answer,
      members: members.map((m) => {
        const id = written[m.handle] ?? m.proposed;
        const dev = id && devs.has(id) ? id : null;
        return { handle: m.handle, question: m.question, role: m.role, dev, gathered: dev ? null : gather(m, asked) };
      }),
    };
  }));
}

export const inquiry = (name: string) => inquiries().find((q) => q.name === name);

/** The page of a member: the development, or its atoms. A planned one has none. */
export const pageOf = (m: Member) => m.dev ?? m.gathered?.id ?? null;

/** Gathered developments by the ids they will have. */
export function gathered(): Map<string, Gathered> {
  return new Map(inquiries().flatMap((q) => q.members.flatMap((m) => (m.gathered ? [[m.gathered.id, m.gathered] as const] : []))));
}

export interface Between {
  from: string;
  needs: string;
  to: string;
  for: string;
  reason: string;
}
/** What one inquiry takes from another of the same tree: transcribed, or from the table of a map. */
export function between(): Between[] {
  return [
    ...transcription.between.map((b) => ({ ...b, reason: "" })),
    ...transcription.inquiries.flatMap((t) => maps().get(t.name)!.outer.map((e: Edge & { inquiry: string }) => ({ from: e.inquiry, needs: e.from, to: t.name, for: e.to, reason: e.reason }))),
  ];
}

/** What joins an inquiry of one tree to an inquiry of another. */
export interface Across {
  from: string;
  to: string;
  kind: "need" | "comparison";
  /** Why, as Markdown: from the overview, if it says. */
  reason: string;
  /** Atoms the first inquiry shows and developments of the second assume or their atoms require. */
  atoms: string[];
}
export function across(): Across[] {
  if (g.__archeAcross) return g.__archeAcross;
  const treeOf = new Map(transcription.inquiries.map((t) => [t.name, t.tree]));
  const overview = new Map(transcription.trees.map((t) => [t.name, "overview" in t && t.overview ? parseMeetings(readText(t.overview)) : null]));
  const out: Across[] = transcription.across.map((a) => ({
    from: a.from,
    to: a.to,
    kind: a.kind as Across["kind"],
    reason: overview.get(treeOf.get(a.to)!)?.get(a.row)?.what ?? "",
    atoms: [],
  }));
  // Where an atom is at home: the first development that shows it.
  const home = new Map<string, string>();
  for (const q of inquiries()) for (const m of q.members) for (const a of m.dev ? developments().get(m.dev)!.shows : []) if (!home.has(a)) home.set(a, q.name);
  for (const q of inquiries()) {
    for (const m of q.members) {
      const d = m.dev ? developments().get(m.dev)! : null;
      const own = d?.shows ?? m.gathered?.shows ?? [];
      const planned = maps().get(q.name)!.members.find((x) => x.handle === m.handle)?.assumes ?? [];
      const takes = [...(d?.assumes.map((a) => a.atom) ?? []), ...planned, ...own.flatMap(needsOf)];
      for (const a of takes) {
        const from = home.get(a);
        if (!from || own.includes(a) || treeOf.get(from) === q.tree) continue;
        let link = out.find((l) => l.from === from && l.to === q.name);
        if (!link) out.push((link = { from, to: q.name, kind: "need", reason: "", atoms: [] }));
        if (!link.atoms.includes(a)) link.atoms.push(a);
      }
    }
  }
  return (g.__archeAcross = out);
}

export function placeOf(page: string): { inquiry: Inquiry; member: Member } | null {
  for (const inquiry of inquiries()) {
    const member = inquiry.members.find((m) => pageOf(m) === page);
    if (member) return { inquiry, member };
  }
  return null;
}

/** Handles in an order in which each comes after what it needs, keeping the map's order otherwise. */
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

/** What follows a development: along the spine, and off it. */
export function nextOf(q: Inquiry, handle: string): { spine: Member[]; side: Member[] } {
  const to = q.edges.filter((e) => e.from === handle).map((e) => e.to);
  const after = q.members.filter((m) => to.includes(m.handle));
  let spine = after.filter((m) => m.role === "spine");
  if (!spine.length && q.members.find((m) => m.handle === handle)?.role === "spine") {
    // No edge upward on the spine: the next one in the spine's own order.
    const order = inOrder(q).filter((m) => m.role === "spine");
    spine = order.slice(order.findIndex((m) => m.handle === handle) + 1).slice(0, 1);
  }
  return { spine, side: after.filter((m) => m.role !== "spine") };
}
