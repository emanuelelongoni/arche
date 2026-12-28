// The treatises, subjects, arcs and turns of the atlas that have a text of their own: library/treatises, library/subjects,
// library/arcs and library/atlas.
// README.md in the first gives the form of the files.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { Marked } from "marked";
import { parse } from "yaml";
import { plan } from "./inquiries";
import { ROOT } from "./repo";
import { escapeHtml, inline, tex } from "./render";

interface Certificate {
  mark: string;
  theorems: string[];
  says: string;
}
export interface Section {
  title: string;
  question: string;
  html: string;
}
export interface Treatise {
  name: string;
  title: string;
  question: string;
  subject: string;
  /** The treatise of the plan, and its tree. */
  plan: string;
  tree: string;
  opening: string;
  sections: Section[];
  /** What a reader must know, how many places are taken on trust, and how many theorems stand behind the page. */
  needs: string;
  trust: number;
  theorems: number;
}

const DIR = path.join(ROOT, "library/treatises");
const SUBJECTS = path.join(ROOT, "library/subjects");
const ARCS = path.join(ROOT, "library/arcs");
const ATLAS = path.join(ROOT, "library/atlas");
const NAMESPACE = /^Arche\.(Developments\.Treatises|Lessons\.Astra\.\w+)\./;
const marked = new Marked({ gfm: true });
export const SIGN = '<svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2.5 1v10M2.5 6h8.5"/></svg>';

/** Quotation marks and apostrophes, outside the mathematics. */
const quote = (s: string) =>
  s
    .split(/(\$\$[^]+?\$\$|\$[^$]+?\$)/)
    .map((x, i) => (i % 2 ? x : x.replace(/(^|[\s(\[*])"/gm, "$1“").replace(/"/g, "”").replace(/'/g, "’")))
    .join("");

/** The names of the treatises that are written. */
const names = (dir: string): string[] => (existsSync(dir) ? readdirSync(dir).filter((f) => /^[a-z]+\.md$/.test(f)).map((f) => f.slice(0, -3)) : []);
export const treatiseNames = (): string[] => names(DIR);
/** The names of the subjects that are written; each is the id of its tree in the plan. */
export const subjectNames = (): string[] => names(SUBJECTS);
/** The names of the arcs that are written; each is the id of its arc in the plan. */
export const arcNames = (): string[] => names(ARCS);
/** The names of the turns of the atlas that are written; each is the id of its turn in the plan. */
export const turnNames = (): string[] => names(ATLAS);

const g = globalThis as typeof globalThis & { __archeTreatises?: Map<string, Treatise>; __archeSubjects?: Map<string, Treatise>; __archeArcs?: Map<string, Treatise>; __archeTurns?: Map<string, Treatise> };
export function treatises(): Map<string, Treatise> {
  return (g.__archeTreatises ??= new Map(treatiseNames().map((n) => [n, read(DIR, n)])));
}
export function subjects(): Map<string, Treatise> {
  return (g.__archeSubjects ??= new Map(subjectNames().map((n) => [n, read(SUBJECTS, n)])));
}
export function arcs(): Map<string, Treatise> {
  return (g.__archeArcs ??= new Map(arcNames().map((n) => [n, read(ARCS, n)])));
}
export function turns(): Map<string, Treatise> {
  return (g.__archeTurns ??= new Map(turnNames().map((n) => [n, read(ATLAS, n)])));
}
/** The written treatise of a treatise of the plan. */
export const written = (planned: string): Treatise | undefined => [...treatises().values()].find((t) => t.plan === planned);

function read(dir: string, name: string): Treatise {
  const [, head, text] = /^---\n([^]*?)\n---\n([^]*)$/.exec(readFileSync(path.join(dir, `${name}.md`), "utf8"))!;
  const meta = parse(head) as { title: string; question: string; subject: string; treatise?: string; tree?: string; arc?: string; turn?: string; needs: string };
  const proofs = path.join(dir, "certificates", `${name}.json`);
  const certificates = existsSync(proofs) ? (JSON.parse(readFileSync(proofs, "utf8")) as Certificate[]) : [];
  const twice = certificates.find((c, i) => certificates.findIndex((x) => x.mark === c.mark) !== i);
  if (twice) throw new Error(`${name}: two certificates have the mark ${twice.mark}`);
  const tree = plan().trees.find((t) => (meta.treatise ? t.treatises.some((s) => s.id === meta.treatise) : t.id === meta.tree));
  const arc = plan().arcs.find((a) => a.id === meta.arc);
  const turn = plan().turns.find((u) => u.id === meta.turn);
  if (!tree && !arc && !turn) throw new Error(`${name}: the plan has no ${meta.turn ?? meta.arc ?? meta.treatise ?? meta.tree}`);
  const inquiries = tree?.treatises.find((s) => s.id === meta.treatise)?.inquiries ?? [];
  let notes = 0;
  let trust = 0;
  let signs = 0;
  const boxes: string[] = [];

  /** The sign after a claim, with its note. The note is put after the paragraph. */
  const sign = (mark: string): string => {
    const c = certificates.find((x) => x.mark === mark);
    if (!c) throw new Error(`${name}: no certificate for ${mark}`);
    if (!c.theorems.length) return "";
    const id = `lean-${++signs}`;
    const says = c.says.replace(/^(Status: proved[^.]*\.|Certified( in part)?[.:,]?( for psi:)?) */, "");
    const tell = signs === 1 ? '<small class="tell">checked by Lean</small>' : "";
    return (
      `<button type="button" class="cert" aria-expanded="false" aria-controls="${id}" aria-label="What Lean has checked here">${SIGN}</button>${tell}` +
      `<!--note ${boxes.push(`<div class="lean" id="${id}" hidden><p>Checked by Lean: ${escapeHtml(says)}</p><p><code>${c.theorems.map((t) => t.replace(NAMESPACE, "")).join(", ")}</code></p></div>`) - 1}-->`
    );
  };
  const md = (source: string): string => {
    const stock: string[] = [];
    const keep = (s: string) => `@@${stock.push(s) - 1}@@`;
    const s = quote(source)
      .replace(/\$\$([^]+?)\$\$|\$([^$]+?)\$/g, (_, d?: string, i?: string) => keep(tex(d ?? i!, d !== undefined)))
      .replace(/\]\(R:([^)]+)\)/g, (_, id: string) => {
        if (!existsSync(path.join(ROOT, "library/developments", `${id}.md`))) throw new Error(`${name}: no reading ${id}`);
        return `](/read/${id})`;
      })
      .replace(/\{T(0?):([^}]*)\}/g, (_, none: string, t: string) => {
        trust++;
        if (none) return `<span class="trust"><b>On trust.</b> ${t}</span>`;
        const mark = `T${++notes}`;
        const s = sign(mark);
        const part = /part/.test(certificates.find((c) => c.mark === mark)!.says.slice(0, 20));
        return `<span class="trust"><b>On trust.</b> ${t}${s && (part ? " Lean has checked a part of it." : " Lean has checked it.")}${s && keep(s)}</span>`;
      })
      // What experiments show is no theorem that waits for its proof. It has to name the experiment.
      .replace(/\{O:([^}]*)\}/g, (_, t: string) => {
        if (!/\]\(https:/.test(t)) throw new Error(`${name}: an observation links to the experiment: ${t}`);
        return `<span class="trust observed"><b>Observed.</b> ${t}</span>`;
      })
      .replace(/ ?\{([a-z]+)\}/g, (_, mark: string) => keep(sign(mark)));
    let html = (marked.parse(s) as string).replace(/\[\[#(\w+)\]\]/g, '<i class="at" data-at="$1"></i>');
    // A link to a treatise that is not here yet: its words stay, and say so. It is a link again as soon as the treatise is there.
    html = html.replace(/<a href="\/treatise\/([\w-]+)(?:#[^"]*)?">([\s\S]*?)<\/a>/g, (whole, id: string, words: string) => (existsSync(path.join(DIR, `${id}.md`)) ? whole : `${words} <span class="to-come">(to come)</span>`));
    // A formula keeps the stop after it, and a sign the word before it.
    html = html.replace(/@@(\d+)@@([.,;:?!)]*)/g, (_, n: string, stop: string) => (stop && !stock[+n].startsWith("<button") ? `<span class="nb">${stock[+n]}${stop}</span>` : stock[+n] + stop));
    html = html.replace(/([^\s<>]+)(<button type="button" class="cert"[^]*?<\/button>)/g, '<span class="nb">$1&#8288;$2</span>');
    html = html.replace(/<p>((?:\s*\[\[\w+\|[^\]]+\]\])+)\s*<\/p>/g, (_, b: string) => `<div class="do">${b.replace(/\[\[(\w+)\|([^\]]+)\]\]/g, '<button type="button" data-do="$1">$2</button>')}</div>`);
    // The notes of the signs stand after the paragraph or the list in which the signs are.
    return html.replace(/<(p|ul|ol)>[^]*?<\/\1>/g, (block) => {
      const found: string[] = [];
      const rest = block.replace(/<!--note (\d+)-->/g, (_, n: string) => (found.push(boxes[+n]), ""));
      return rest + found.join("");
    });
  };

  const [opening, ...parts] = text.split(/^## /m);
  // The parts of a subject: a treatise that is written, or its place in the plan.
  const shelf = () =>
    `<ul>${tree!.treatises
      .map((s) => {
        const file = treatiseNames().find((n) => new RegExp(`^treatise: ${s.id}$`, "m").test(readFileSync(path.join(DIR, `${n}.md`), "utf8")));
        return `<li><a href="${file ? `/treatise/${file}` : `/plan/${tree!.id}#${s.id}`}">${inline(s.title)}</a>${file ? " <small>written</small>" : ""}</li>`;
      })
      .join("")}</ul>`;
  const list = () => `<ul>${inquiries.map((q) => `<li><a href="/inquiry/${q.id}">${inline(q.question)}</a></li>`).join("")}</ul>`;
  // The steps of an arc: the inquiries it passes through, and what the idea becomes in each. For a turn of the atlas, the inquiries it asks.
  const steps = () => {
    const question = new Map(plan().trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.map((q) => [q.id, q.question] as const))));
    if (turn) return `<ul>${[turn.root, ...turn.through].map((id) => `<li><a href="/inquiry/${id}">${inline(question.get(id)!)}</a></li>`).join("")}</ul>`;
    return `<ol class="steps">${arc!.steps.map(([id, what]) => `<li><a href="/inquiry/${id}">${inline(question.get(id)!)}</a> ${inline(what)}</li>`).join("")}</ol>`;
  };
  const first = md(opening);
  const sections = parts.map((part): Section => {
    const [title, ...lines] = part.split("\n");
    let question = "";
    const body = lines.join("\n").replace(/^@ (.*)\n/m, (_, q: string) => ((question = quote(q)), ""));
    return { title: quote(title), question, html: /^::treatises$/m.test(body)
        ? body.split(/^::treatises$/m).map(md).join(shelf())
        : md(body.replace(/^::(inquiries|steps)$/m, "")) + (/^::inquiries$/m.test(body) ? list() : /^::steps$/m.test(body) ? steps() : "") };
  });
  return {
    name,
    title: meta.title,
    question: meta.question,
    subject: meta.subject,
    plan: meta.treatise ?? "",
    tree: tree?.id ?? "",
    opening: first,
    sections,
    needs: md(meta.needs.trim()),
    trust,
    theorems: new Set(certificates.flatMap((c) => c.theorems)).size,
  };
}
