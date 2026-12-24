// What a map says, as data. Pure functions of its text, without imports, so that
// scripts/check-inquiries.mjs reads the maps with the same code as the pages.

export type Role = "spine" | "tangent" | "connection";

export interface MapMember {
  handle: string;
  /** The question in the map, as Markdown. */
  question: string;
  role: Role;
  /** The id the development will have, if the map proposes one. */
  proposed: string | null;
  purpose: string;
  /** Atoms and units of an index (`R.…`) that the map names for it, in the map's order. */
  names: string[];
  /** Atoms it takes as known. */
  assumes: string[];
}
export interface Edge {
  from: string;
  to: string;
  optional: boolean;
  reason: string;
}
/** An edge that begins in another inquiry. */
export interface OuterEdge extends Edge {
  inquiry: string;
}
/** An atom the map asks for, that was not in the library when the map was written. */
export interface Asked {
  id: string;
  /** The developments of this map it is for. */
  for: string[];
}
export interface ParsedMap {
  fullQuestion: string;
  answer: string;
  members: MapMember[];
  edges: Edge[];
  outer: OuterEdge[];
  asked: Asked[];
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

/** Rows of the tables in a text. A bar inside mathematics is written `\|` or `\lvert`, never bare. */
const rows = (text: string): string[][] =>
  text.split("\n").flatMap((l) => (/^\|(?!\s*:?-)/.test(l) ? [l.split("|").slice(1, -1).map((c) => c.trim())] : []));

const ticked = (s: string) => [...s.matchAll(/`([^`\s]+\.[^`\s]+)`/g)].map((m) => m[1]);

export function parseMap(text: string): ParsedMap {
  const members: MapMember[] = [];
  const devs = section(text, /^## \d+\. The developments/);
  let role: Role = "spine";
  /** Where a side branch says it leaves from: "*Tangent; from **field**.*" */
  const leaves: Edge[] = [];
  for (const line of devs.split("\n")) {
    const h = /^### (\w+)/.exec(line);
    if (h) role = /^Spine/i.test(h[1]) ? "spine" : /^Connection/i.test(h[1]) ? "connection" : "tangent";
    const m = /^(- )?\*\*([a-z0-9-]+)\. (.+?)\*\*(.*)$/.exec(line);
    if (m) {
      // Under "Connection and tangents" the entry itself says which of the two it is.
      const own = /\*(Connection|Tangent)\b/.exec(m[4])?.[1].toLowerCase() as Role | undefined;
      members.push({ handle: m[2], question: m[3], role: own ?? role, proposed: /Proposed id `([^`]+)`/.exec(m[4])?.[1] ?? null, purpose: "", names: [], assumes: [] });
      const from = m[1] ? /\bfrom \*\*([a-z0-9-]+)\*\*/i.exec(m[4])?.[1] : undefined;
      if (from) leaves.push({ from, to: m[2], optional: false, reason: "" });
      continue;
    }
    const last = members.at(-1);
    const part = /^- \*(Purpose|Assumes)\.\*\s*(.*)$/.exec(line);
    if (!last || !part) continue;
    if (part[1] === "Purpose") last.purpose = part[2];
    else last.assumes = ticked(part[2]);
  }
  const known = new Map(members.map((m) => [m.handle, m]));

  const edges: Edge[] = [];
  const outer: OuterEdge[] = [];
  const order = section(text, /^## \d+\. The partial order/);
  for (const c of rows(order)) {
    const [from, to] = c;
    const reason = c.slice(2).join("|");
    const e = { from, to, optional: /^Optional/i.test(reason), reason };
    const away = /^([a-z0-9-]+) \(of ["“]([a-z-]+)["”]\)$/.exec(from);
    if (!known.has(to)) continue;
    if (away) outer.push({ ...e, from: away[1], inquiry: away[2] });
    else if (known.has(from)) edges.push(e);
  }
  // A side branch the table leaves out grows from where its entry says, or else from where the diagram has it.
  const arrives = (h: string) => edges.some((e) => e.to === h);
  for (const e of leaves) if (known.has(e.from) && !arrives(e.to)) edges.push(e);
  const nodes = new Map([...order.matchAll(/^\s+([A-Z][A-Za-z0-9]*)[[(]+"([a-z0-9-]+)(?:<br\/>[^"]*)?"[\])]+/gm)].map((m) => [m[1], m[2]]));
  const drawn = [...order.matchAll(/^\s+([A-Z][A-Za-z0-9]*) (?:==>|-->|-\.->)(?:\|[^|]*\|)? ([A-Z][A-Za-z0-9]*)\s*$/gm)].map((m) => ({ from: nodes.get(m[1]) ?? "", to: nodes.get(m[2]) ?? "" }));
  const without = new Set(members.filter((m) => m.role !== "spine" && !arrives(m.handle)).map((m) => m.handle));
  for (const e of drawn) if (known.has(e.from) && without.has(e.to)) edges.push({ ...e, optional: false, reason: "" });

  // The atoms: tables with a row for each development, and a list of those still to be written then.
  for (const heading of [/^### Held/, /^### Promised/]) {
    for (const [handle, ...cells] of rows(section(text, heading))) {
      const m = known.get(handle);
      for (const id of ticked(cells.join(" "))) if (m && !m.names.includes(id)) m.names.push(id);
    }
  }
  const asked: Asked[] = [];
  for (const line of section(text, /^### Missing from both/).split("\n")) {
    const m = /^- \*\*[A-Z]\d+\*\* `([^`]+)`(.*)$/.exec(line);
    if (!m) continue;
    const wants = [.../\*For\*(.*)$/.exec(m[2])?.[1].split(/\.\s/)[0].matchAll(/\*\*([a-z0-9-]+)\*\*( of ["“])?/g) ?? []].flatMap((x) => (!x[2] && known.has(x[1]) ? [x[1]] : []));
    // A proof, a witness or a comparison without a word of its own goes where its statement goes.
    const parent = asked.findLast((a) => m[1].startsWith(`${a.id}.`));
    asked.push({ id: m[1], for: wants.length ? wants : (parent?.for ?? []) });
  }

  const about = section(text, /^## 1\./);
  return { members, edges, outer, asked, fullQuestion: afterBold(about, /^\*\*The question/), answer: afterBold(about, /^\*\*The answer/) };
}

/** How a subject meets another: rows of the overview's table, by the inquiry each is about. */
export function parseMeetings(text: string): Map<string, { what: string; decision: string }> {
  const out = new Map<string, { what: string; decision: string }>();
  for (const [name, what, decision] of rows(section(text, /^## \d+\. How they are related to/))) {
    if (decision) out.set(name.replace(/\s*\(\d+\)$/, ""), { what, decision });
  }
  return out;
}
