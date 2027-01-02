// Everything the library knows about one atom, gathered for its page. Server only.
import { atomTitle, inline, labelHtml, titleHtml, isUntitled } from "./render";
import { hasAtom, incoming, loadAtom, type Atom } from "./repo";
import { lineToHtml } from "./study/words";

/** Some reasons name an atom by its id. A reader is given its title. */
const named = (s: string) => s.replace(/(?<![\w./[|:`-])[a-z]+(?:\.[\w-]*\w)+/g, (id) => (hasAtom(id) && !isUntitled(id) ? `“${atomTitle(id)}”` : id));
/** Reasons are written with TeX or in plain text. */
const said = (s: string) => (s.includes("$") || s.includes("[[") ? noLinks(inline(named(s))) : lineToHtml(named(s).replace(/\$([^$]*)\$/g, "$1")));
const noLinks = (html: string) => html.replace(/<\/?a\b[^>]*>/g, "");

export { said };

export interface Tie {
  id: string;
  title: string;
  reason: string;
}
/** How the statement stands to its neighbours. Above it what says more, below it what says less. */
export interface Compass {
  stronger: Tie[];
  weaker: Tie[];
  same: Tie[];
  apart: Tie[];
  light: Tie[];
}
type Side = keyof Compass;
// Said by this atom about another, and said by another about this one.
const OUT: Record<string, Side> = { generalises: "weaker", specialises: "stronger", "equivalent-to": "same", "same-idea-as": "same", "confusable-with": "apart", "contrasts-with": "apart", "implies-in-context": "weaker", illuminates: "light" };
const IN: Record<string, Side> = { ...OUT, generalises: "stronger", specialises: "weaker", "implies-in-context": "stronger" };

export function compassOf(a: Atom): Compass {
  const out: Compass = { stronger: [], weaker: [], same: [], apart: [], light: [] };
  const seen = new Set<string>([a.id]);
  const add = (side: Side | undefined, id: string, reason?: string) => {
    if (!side || seen.has(id) || !hasAtom(id)) return;
    seen.add(id);
    out[side].push({ id, title: labelHtml(id), reason: reason ? said(reason) : "" });
  };
  for (const r of a.relations ?? []) if (r?.target) add(OUT[r.relation], r.target, r.reason);
  for (const id of incoming(a.id).relatedBy) {
    const b = loadAtom(id);
    // An example that says it illuminates the statement has its own place on the page.
    if (!b || ["example", "refuted-claim", "problem", "solution", "witness", "comparison"].includes(b.kind)) continue;
    for (const r of b.relations ?? []) if (r?.target === a.id) add(IN[r.relation], id, r.reason);
  }
  return out;
}

export interface ProofView {
  id: string;
  title: string;
  gist: string;
  /** What it uses beyond what the statement itself needs, those with a name first. */
  needs: { id: string; title: string }[];
  techniques: Tie[];
  steps: { id: string; html: string; after: string }[];
  hypotheses: { html: string; steps: string }[];
}
const number = (s: string) => s.replace(/^s(\d+)$/, "$1");
/** Whoever needs a proof is told the statement it proves. */
const required = (a: Atom | null | undefined) => (a?.requires ?? []).flatMap((r) => (r && hasAtom(r.atom) ? [loadAtom(r.atom)?.proves ?? r.atom] : []));
export function proofView(id: string): ProofView {
  const a = loadAtom(id)!;
  const steps = (a.steps ?? []).filter((s) => s?.output);
  const known = new Set(a.proves ? required(loadAtom(a.proves)) : []);
  return {
    id,
    title: isUntitled(id) ? "" : titleHtml(id),
    gist: a.gist ? noLinks(inline(a.gist)) : "",
    needs: [...new Set(required(a))]
      .filter((n) => n !== a.proves && !known.has(n) && hasAtom(n))
      .sort((x, y) => Number(isUntitled(x)) - Number(isUntitled(y)))
      .map((n) => ({ id: n, title: noLinks(labelHtml(n)) })),
    techniques: (a.techniques ?? []).flatMap((t) => (t?.atom && hasAtom(t.atom) ? [{ id: t.atom, title: noLinks(titleHtml(t.atom)), reason: t.citation ? noLinks(inline(t.citation)) : "" }] : [])),
    // Where a step rests on something other than the one before it, that is worth saying.
    steps: steps.map((s, i) => {
      const after = s.after ?? [];
      const plain = i === 0 ? !after.length : after.length === 1 && after[0] === steps[i - 1].id;
      return { id: s.id, html: noLinks(inline(s.output!)), after: plain || !after.length ? "" : `from ${after.map(number).join(" and ")}` };
    }),
    hypotheses: (a.hypotheses ?? []).filter((h) => h?.hypothesis).map((h) => ({ html: said(h.hypothesis), steps: (h.used_in ?? []).length && (h.used_in ?? []).length < steps.length ? (h.used_in ?? []).map(number).join(", ") : "" })),
  };
}

/** What a statement is used for: a proof that needs it counts for what it proves. */
export function usesOf(id: string): { id: string; kind: string }[] {
  const seen = new Set<string>([id]);
  const out: { id: string; kind: string }[] = [];
  for (const u of incoming(id).usedBy) {
    const a = loadAtom(u);
    const about = a?.proves ?? a?.refutes ?? a?.solves ?? u;
    if (seen.has(about)) continue;
    seen.add(about);
    const kind = loadAtom(about)?.kind;
    if (kind && ["statement", "definition", "technique"].includes(kind)) out.push({ id: about, kind });
  }
  // Those with a name first: they are the ones a reader may know.
  return out.sort((p, q) => Number(isUntitled(p.id)) - Number(isUntitled(q.id)) || p.id.localeCompare(q.id));
}

/** Exercises: first those written for the statement, then those that train it (lib/practises.ts), then those that name it, then those whose solution calls on it; the easier first. */
export function problemsOf(id: string): { id: string; html: string }[] {
  const rank = (p: string) => {
    const a = loadAtom(p);
    const said = [...(a?.requires ?? []).map((r) => r?.atom), ...(a?.relations ?? []).map((r) => r?.target), ...(a?.references ?? [])];
    return p.startsWith(`x.${id}.`) ? 0 : incoming(p).practises.includes(id) ? 1 : said.includes(id) ? 2 : 3;
  };
  return incoming(id)
    .problems.map((p) => ({ id: p, rank: rank(p), level: loadAtom(p)?.task?.level ?? 9 }))
    .sort((a, b) => a.rank - b.rank || a.level - b.level || a.id.localeCompare(b.id))
    .map((p) => ({ id: p.id, html: noLinks(inline(opening(loadAtom(p.id)?.body ?? ""))) }));
}
/** What a problem asks, without its displayed parts: its first paragraphs, up to about three lines. */
function opening(body: string): string {
  const paras = body.replace(/^\s*\*\*[^\n]*\*\*\s*\n/, "").split(/\n\s*\n/).map((p) => p.trim()).filter((p) => p && !p.startsWith("$$"));
  let out = "";
  for (const p of paras) {
    if (out && out.length + p.length > 260) return `${out} …`;
    out += (out ? " " : "") + p.replace(/^>\s?/gm, "").replace(/\n/g, " ").replace(/\$\$/g, () => "$"); // a displayed formula inside a sentence stays in its line
  }
  return out;
}
