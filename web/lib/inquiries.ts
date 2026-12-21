import transcription from "../data/inquiries.json";
import { readText } from "./repo";
import { developments } from "./developments";

export type Role = "spine" | "tangent" | "connection";

export interface Member {
  handle: string;
  /** The question in the map, as Markdown. */
  question: string;
  role: Role;
  /** The development, when it is written. */
  dev: string | null;
}
export interface Edge {
  from: string;
  to: string;
  optional: boolean;
  reason: string;
}
export interface Inquiry {
  name: string;
  title: string;
  question: string;
  fullQuestion: string;
  answer: string;
  members: Member[];
  edges: Edge[];
}

/** The part of a map between a heading that starts with `from` and the next heading of its level or above. */
function section(text: string, from: RegExp): string {
  const lines = text.split("\n");
  const start = lines.findIndex((l) => /^#+ /.test(l) && from.test(l));
  if (start < 0) return "";
  const level = /^#+/.exec(lines[start])![0].length;
  const end = lines.findIndex((l, i) => i > start && (/^(#+) /.exec(l)?.[1].length ?? 99) <= level);
  return lines.slice(start + 1, end < 0 ? undefined : end).join("\n");
}

/** Paragraphs from the one that opens with a bold phrase to the next one that does. */
function afterBold(text: string, phrase: RegExp): string {
  const paras = text.trim().split(/\n{2,}/);
  const i = paras.findIndex((p) => phrase.test(p));
  if (i < 0) return "";
  const j = paras.findIndex((p, k) => k > i && /^\*\*/.test(p));
  return paras.slice(i, j < 0 ? undefined : j).join("\n\n").replace(/^\*\*.+?\*\*\s*/, "");
}

export function parseMap(text: string): Pick<Inquiry, "fullQuestion" | "answer" | "edges"> & { members: Omit<Member, "dev">[] } {
  const members: Omit<Member, "dev">[] = [];
  const devs = section(text, /^## \d+\. The developments/);
  let role: Role = "spine";
  for (const line of devs.split("\n")) {
    const h = /^### (\w+)/.exec(line);
    if (h) role = /^Spine/i.test(h[1]) ? "spine" : /^Connection/i.test(h[1]) ? "connection" : "tangent";
    const m = /^\*\*([a-z0-9-]+)\. (.+?)\*\*/.exec(line);
    if (m) members.push({ handle: m[1], question: m[2], role });
  }
  const known = new Set(members.map((m) => m.handle));
  const edges = section(text, /^### Edges/)
    .split("\n")
    .flatMap((l) => {
      const c = l.split("|").map((x) => x.trim());
      return known.has(c[1]) && known.has(c[2]) ? [{ from: c[1], to: c[2], optional: /^Optional/i.test(c[3] ?? ""), reason: c.slice(3, -1).join("|") }] : [];
    });
  const about = section(text, /^## 1\./);
  return { members, edges, fullQuestion: afterBold(about, /^\*\*The question/), answer: afterBold(about, /^\*\*The answer/) };
}

const g = globalThis as typeof globalThis & { __archeInquiries?: Inquiry[] };

export function inquiries(): Inquiry[] {
  if (g.__archeInquiries) return g.__archeInquiries;
  const devs = developments();
  return (g.__archeInquiries = transcription.inquiries.map((t) => {
    const map = parseMap(readText(t.map));
    const written = t.written as Record<string, string | undefined>;
    return {
      name: t.name,
      title: t.title,
      question: t.question,
      ...map,
      members: map.members.map((m) => {
        const dev = written[m.handle];
        return { ...m, dev: dev && devs.has(dev) ? dev : null };
      }),
    };
  }));
}

export const between = transcription.between;

export function placeOf(dev: string): { inquiry: Inquiry; member: Member } | null {
  for (const inquiry of inquiries()) {
    const member = inquiry.members.find((m) => m.dev === dev);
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
