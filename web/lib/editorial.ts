// What an editor says about a page of the live site. The same fields as a note at the desk (tools/desk/store.mjs), so
// that whoever works on comments reads both alike.

import type { Anchor } from "./anchor";

/** The part of the page that is meant. Null stands for the page as a whole. */
export interface Spot extends Anchor {
  /** The address as it was open, with what follows `?` and `#`. */
  address: string;
  /** The atom, when it lay open beside the page. */
  within: string | null;
}
export interface Comment {
  id: string;
  page: string;
  title: string;
  spot: Spot | null;
  words: string;
  /** The commit of the site that it was written on. */
  version: string | null;
  at: string;
  reply: string | null;
  /** When it was settled. Until then it asks for a change. */
  settled: string | null;
  /** When it was given to Claude. */
  handed: string | null;
  by: string;
  mine: boolean;
}

export const LONGEST = 10_000;
const LIMITS = { kind: 40, quote: 8000, before: 300, after: 300, way: 1500, heading: 400, address: 1000, within: 200 };
const text = (x: unknown, most: number): x is string => typeof x === "string" && x.length <= most && !x.includes("\0");

/** An address on this site, and not one that leads elsewhere. */
export const isPage = (x: unknown): x is string => text(x, 500) && /^\/(?![/\\])[^?#\s]*$/.test(x);

const isId = (x: unknown): x is string => text(x, 36) && /^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/.test(x);

/** What a browser sent, with nothing in it that is not a comment, or null. */
export function readComment(sent: unknown): Pick<Comment, "id" | "page" | "title" | "spot" | "words"> | null {
  if (!sent || typeof sent !== "object") return null;
  const { id, page, title, spot, words } = sent as Record<string, unknown>;
  if (!isId(id)) return null;
  if (!isPage(page) || !text(title, 500) || !text(words, LONGEST) || !words.trim()) return null;
  if (spot === null || spot === undefined) return { id, page, title, words: words.trim(), spot: null };
  if (typeof spot !== "object") return null;
  const clean: Record<string, string | null> = {};
  for (const [name, most] of Object.entries(LIMITS)) {
    const x = (spot as Record<string, unknown>)[name] ?? (name === "heading" || name === "within" ? null : "");
    if (x !== null && !text(x, most)) return null;
    clean[name] = x;
  }
  return { id, page, title, words: words.trim(), spot: clean as unknown as Spot };
}

/** What Claude says to a comment. Without a reply it only takes it. */
export interface Answer {
  id: string;
  /** The comment's `changed`, as it was read. */
  changed: string;
  reply: string | null;
  settles: boolean;
}
export function readAnswers(sent: unknown): Answer[] | null {
  if (!Array.isArray(sent) || !sent.length || sent.length > 200) return null;
  const out: Answer[] = [];
  for (const x of sent as Record<string, unknown>[]) {
    if (!x || typeof x !== "object" || !isId(x.id) || !text(x.changed, 40) || !/^\d{4}-\d\d-\d\d \d\d:\d\d:\d\d[\d.:+-]*$/.test(x.changed)) return null;
    const { id, changed, reply = null, settles = false } = x;
    if ((reply !== null && !(text(reply, LONGEST) && reply.trim())) || typeof settles !== "boolean" || (settles && reply === null)) return null;
    out.push({ id, changed, reply: reply && (reply as string).trim(), settles });
  }
  return out;
}

const quoted = (words: string) => words.trim().split("\n").map((l) => `  > ${l}`).join("\n");
/** Comments in words, for Claude, page by page and the oldest first. The desk hands over in the same form. */
export function handing(comments: Comment[]): string {
  const lines = ["## Comments from the live site"];
  for (const [page, some] of Map.groupBy([...comments].sort((a, b) => a.at.localeCompare(b.at)), (c) => c.page)) {
    lines.push(`${some[0].title} (\`${page}\`):`);
    for (const c of some) {
      const s = c.spot;
      const at = [s?.kind, s?.within && `in ${s.within}`, s?.heading && `under "${s.heading}"`, s?.quote && `"${s.quote.replace(/\s+/g, " ").slice(0, 200)}"`].filter(Boolean).join(", ");
      lines.push(`- \`${c.id}\`${at ? ` on ${at}` : ""}${c.version ? `, version ${c.version.slice(0, 12)}` : ""}\n${quoted(c.words)}`);
    }
  }
  return lines.join("\n");
}
