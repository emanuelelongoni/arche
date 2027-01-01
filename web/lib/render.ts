// Atom bodies and prose to HTML. The display conventions are those of tools/render_development.py.
import katex from "katex";
import { Marked } from "marked";
import { once } from "./once";
import { hasAtom, hasReading, loadAtom } from "./repo";
import { onSite } from "./subjectKeys";

const marked = new Marked({ gfm: true });

export const escapeHtml = (s: string) =>
  s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]!);

/** An index `[G : K]` is one word: without the braces TeX may end a line after the colon. */
const INDEX = /(?<![\\\w])(?<!\\left|\\bigl|\\Bigl)\[([^[\]\\{}]+:[^[\]{}]+)\](?!\w)/g;

export function tex(src: string, displayMode = false): string {
  return katex.renderToString(displayMode ? src : src.replace(INDEX, "{[$1]}"), { displayMode, throwOnError: false, strict: "ignore" });
}

const MATH = /\$\$([\s\S]+?)\$\$|\$([\s\S]+?)\$/g;
/** `[[id]]`, or `[[id|words]]` where the sentence wants its own words. */
const REF = /\[\[([A-Za-z][\w.\-]*)(?:\|([^\]]+))?\]\]/g;

/** Applies `f` to the text between the mathematics and leaves the mathematics alone. */
function outsideMath(md: string, f: (s: string) => string): string {
  let out = "";
  let last = 0;
  for (const m of md.matchAll(MATH)) {
    out += f(md.slice(last, m.index)) + m[0];
    last = m.index + m[0].length;
  }
  return out + f(md.slice(last));
}

/** The title-like heading of an atom, as Markdown: its title, its opening bold heading, or its id. */
export function atomTitle(id: string, depth = 0): string {
  const a = loadAtom(id);
  if (!a) return id;
  const bold = /^\s*\*\*([\s\S]+?)\*\*/.exec(a.body);
  let t: string;
  if (a.title) t = a.title;
  else if (bold) t = bold[1].trim().replace(/\.+$/, "").trim();
  else if (a.kind === "technique" && a.details?.name) t = a.details.name;
  else if (a.kind === "witness" && a.refutes && depth === 0) t = "Witness for: " + atomTitle(a.refutes, depth + 1);
  else if (a.kind === "solution" && a.solves && depth === 0) t = "Solution of: " + atomTitle(a.solves, depth + 1);
  else return id;
  return t.replace(REF, (_, r: string, w?: string) => w ?? (depth === 0 ? atomTitle(r, depth + 1) : r));
}

/**
 * The words of a link to an atom. A heading such as "Proposition (when two cosets are equal)" gives
 * what is in its brackets, so that a sentence that puts the link in brackets does not double them.
 */
function linkText(id: string): string {
  const t = atomTitle(id);
  return loadAtom(id)?.title ? t : (NAMED.exec(t)?.[1] ?? t);
}
const NAMED = /^(?:Definition|Theorem|Lemma|Proposition|Corollary|Example|Remark)\s*\(([\s\S]+)\)$/;

/** Whether an atom has a heading of its own, so that a page need not fall back on its id. */
export const isUntitled = (id: string) => atomTitle(id) === id;

export interface RenderOptions {
  /** Atoms shown on this page: references to them stay on it. */
  onPage?: ReadonlySet<string>;
}

/** With words of its own a link may hold a formula, so those are looked for first, in the whole text. */
const WORDED = /\[\[([A-Za-z][\w\-]*\.[\w.\-]+)\|([^\]]+)\]\]/g;

function refs(md: string, { onPage }: RenderOptions): string {
  const link = (id: string, words: () => string) =>
    hasAtom(id) ? `<a class="ref" href="${onPage?.has(id) ? `#${id}` : `/atom/${id}`}">${words()}</a>` : `<span class="ref">${words()}</span>`;
  return outsideMath(
    once(md, (id) => (hasAtom(id) ? linkText(id) : null)).replace(WORDED, (_, id: string, words: string) => link(id, () => words)),
    (s) => s.replace(REF, (whole, id: string) => (hasAtom(id) ? link(id, () => linkText(id)) : id.includes(".") ? link(id, () => escapeHtml(id)) : whole)),
  );
}

/** Display conventions for atom bodies: item lists, part subheadings, run-in headings. */
export function shape(md: string): string {
  return md
    // Conditions that run along one line, "(i) …; (ii) …; (iii) …", go one under the other.
    .replace(/^\((?:i|a|1)\) [^\n]*\((?:ii|b|2)\) [^\n]*$/gm, (l) => l.replace(/([;,.])\s+(?:and )?(?=\((?:[ivx]+|[b-h]|\d)\) )/g, "$1\n"))
    // Parts of a question, each on its own line whatever the source does with them.
    .replace(/^\*\(([a-h]|i{1,3}|iv|v|vi{0,3}|ix|x)\)\*[ \t]*\n+/gm, "($1) ")
    .replace(/^> (?=\(\d\) )/gm, ">\n> ")
    .replace(/^\(([a-h]|i{1,3}|iv|v|vi{0,3}|ix|x)\)\s+/gm, (_, l: string) => `- <span class="pl">(${l})</span> `)
    .replace(/^\*(?!\*)([^*\n]+?)\*[ \t]*$/gm, '<div class="parthead">$1</div>')
    .replace(/^\*(?!\*)([^*\n]+?)\*(?=\s|$)/gm, '<span class="runin">$1</span>');
}

/** A link to a reading that is not here yet: its words stay, and say so. It is a link again as soon as the reading is there. */
const toCome = (html: string) =>
  html.replace(/<a href="\/read\/([\w.\-]+)(?:#[^"]*)?">([\s\S]*?)<\/a>/g, (whole, id: string, words: string) => (hasReading(id) ? whole : !onSite(id) ? words : `${words} <span class="to-come">(to come)</span>`));

/** Markdown with mathematics to HTML. */
export function md(source: string, options: RenderOptions = {}): string {
  const math: string[] = [];
  const guarded = refs(source, options).replace(MATH, (_, d: string | undefined, i: string | undefined) => {
    math.push(tex(d ?? i ?? "", d !== undefined));
    const token = `@@M${math.length - 1}@@`;
    return d !== undefined ? `\n\n${token}\n\n` : token;
  });
  const html = toCome(marked.parse(guarded, { async: false }))
    // A code span that is exactly the name of an atom leads to it.
    .replace(/<code>([a-z][\w.\-]+)<\/code>/g, (c, id: string) => (id.includes(".") && hasAtom(id) ? `<a class="idref" href="/atom/${id}">${c}</a>` : c))
    .replace(/<table>/g, '<div class="md-body__table-wrap"><table>')
    .replace(/<\/table>/g, "</table></div>")
    .replace(/<ul>(?=\s*<li>(?:<p>)?<span class="pl">)/g, '<ul class="items">');
  return html.replace(/<p>\s*@@M(\d+)@@\s*<\/p>|@@M(\d+)@@(-(?=[A-Za-z])|[,.;:?!)]*)/g, (_, a?: string, b?: string, stop?: string) =>
    // A comma after a formula goes into its last box, so that it cannot begin the next line.
    // So does the hyphen of "$p$-subgroup".
    stop ? math[Number(b)].replace(/(<\/span><\/span><\/span>)$/, `<span class="stop">${stop}</span>$1`) + (math[Number(b)].endsWith("</span></span></span>") ? "" : stop) : math[Number(a ?? b)],
  );
}

export const atomBody = (body: string, options?: RenderOptions) => md(shape(body), options);

/** The body of an atom under its own title: an opening in bold that is the title again is left out. */
export function bodyUnderTitle(id: string, options?: RenderOptions): string {
  const a = loadAtom(id);
  const body = a?.body ?? "";
  return atomBody(a?.title || a?.kind === "refuted-claim" ? body : body.replace(/^\s*\*\*[\s\S]+?\*\*\s*(?=\S)/, ""), options);
}

/** One paragraph's worth of Markdown, without the paragraph. Several paragraphs become lines, so that no tag is left without its partner. */
export const inline = (s: string, options?: RenderOptions) =>
  md(s, options).replace(/^\s*<p>([\s\S]*)<\/p>\s*$/, (whole, inner: string) => {
    const lines = inner.replace(/<\/p>\s*<p>/g, "<br>");
    return lines.includes("</p>") ? whole : lines;
  });

/** A title without links, for places that are links already. */
export const titleHtml = (id: string) => inline(atomTitle(id)).replace(/<\/?a\b[^>]*>/g, "");

/**
 * A name for a list or a leaf. An atom with no heading of its own is named by its first words, since
 * its id says nothing to a reader.
 */
export const labelHtml = (id: string) => inline(label(id)).replace(/<\/?a\b[^>]*>/g, "");

function label(id: string): string {
  const a = loadAtom(id);
  if (isUntitled(id)) return firstWords(id);
  const t = atomTitle(id);
  if (a?.title) return t;
  // Headings of older atoms carry their kind: "Lemma (…)", "False: "…"". The leaf or the tag beside it says that already.
  if (a?.kind === "witness") return "Witness";
  const inner = NAMED.exec(t)?.[1] ?? t.replace(/^(?:False|Refuted)(?: claim)?:\s*/i, "").replace(/^["“]([\s\S]*?)["”]$/, "$1");
  return /^[a-z]/.test(inner) ? inner[0].toUpperCase() + inner.slice(1) : inner;
}

function firstWords(id: string, n = 9): string {
  const body = (loadAtom(id)?.body ?? "").replace(/^\*[^*\n]+\*\s*$/gm, "").replace(REF, (_, r: string, w?: string) => w ?? atomTitle(r));
  const paras = body.split(/\n{2,}/).map((p) => p.trim()).filter((p) => p && !p.startsWith("$$") && !p.startsWith("|"));
  // "Find:" says nothing by itself.
  const para = paras[0]?.endsWith(":") && paras[0].length < 16 ? paras.slice(0, 2).join(" ") : paras[0];
  if (!para) return id;
  const words = para.replace(/\*+/g, "").match(/\$[^$]+\$\S*|\S+/g) ?? [id];
  return words.length > n ? words.slice(0, n).join(" ").replace(/[,.;:]$/, "") + " …" : words.join(" ");
}

const SYMBOL: Record<string, string> = {
  cap: "∩", cup: "∪", cdot: "·", times: "×", rtimes: "⋊", ltimes: "⋉", to: "→", mapsto: "↦", le: "≤", leq: "≤", ge: "≥", ne: "≠", neq: "≠",
  in: "∈", notin: "∉", subseteq: "⊆", trianglelefteq: "⊴", triangleleft: "◁", cong: "≅", equiv: "≡", mid: "∣", nmid: "∤", lt: "<", gt: ">",
  langle: "⟨", rangle: "⟩", lbrace: "{", rbrace: "}", pi: "π", varphi: "φ", phi: "φ", psi: "ψ", rho: "ρ", sigma: "σ", tau: "τ", alpha: "α",
  beta: "β", mu: "μ", Omega: "Ω", omega: "ω", ast: "∗", circ: "∘", infty: "∞", ker: "ker", gcd: "gcd", det: "det", dots: "…", ldots: "…", cdots: "⋯", ell: "ℓ",
  quad: " ", qquad: "  ", pm: "±", iff: "⇔", Rightarrow: "⇒", lvert: "|", rvert: "|", lambda: "λ", delta: "δ", theta: "θ", gamma: "γ",
};
const BB: Record<string, string> = { Z: "ℤ", Q: "ℚ", R: "ℝ", C: "ℂ", N: "ℕ", F: "𝔽" };
const SUP: Record<string, string> = { "0": "⁰", "1": "¹", "2": "²", "3": "³", "4": "⁴", "5": "⁵", "6": "⁶", "7": "⁷", "8": "⁸", "9": "⁹", "-": "⁻", n: "ⁿ" };

/** Plain text for short mathematics, where no typesetting is possible: menus, window titles, labels read aloud. */
export function texText(s: string): string {
  return s
    .replace(/\\bigl|\\bigr|\\Bigl|\\Bigr|\\left|\\right|\\big/g, "")
    .replace(/\\mathbb\s*\{?(\w)\}?/g, (_, c: string) => BB[c] ?? c)
    .replace(/\\(?:operatorname|mathrm|text|mathcal|mathbf|mathit)\s*\{([^{}]*)\}/g, "$1")
    .replace(/\\pmod\s*\{?([^{}\s]+)\}?/g, "(mod $1)")
    .replace(/\\[td]?frac\{([^{}]*)\}\{([^{}]*)\}/g, "$1/$2")
    .replace(/\^\{([\d\-n]+)\}|\^([\dn])/g, (_, a?: string, b?: string) => [...(a ?? b)!].map((c) => SUP[c] ?? c).join(""))
    .replace(/\^\{?\\prime\}?/g, "′")
    .replace(/\\,/g, " ")
    .replace(/\\([A-Za-z]+)\s?/g, (_, w: string) => SYMBOL[w] ?? w)
    .replace(/\\([{}])/g, "$1")
    .replace(/\$/g, "")
    .replace(/_\{([^{}]*)\}/g, "$1")
    .replace(/_/g, "")
    .replace(/\\[;:! ]/g, " ")
    .replace(/\\/g, "");
}

/** Takes the stars of Markdown away, which stand in pairs around words or begin a line, and leaves the star of a C*-algebra and those in formulas. */
export const unstarred = (s: string) => {
  const formulas: string[] = [];
  return s
    .replace(/\$\$[^]+?\$\$|\$[^$]+\$/g, (f) => `\uE000${formulas.push(f) - 1}\uE001`)
    .replace(/^\s*\*\s+/gm, "")
    .replace(/(?<![\p{L}\p{N}*])(\*{1,3})(?=[^\s*])((?:(?!\n\s*\n)[^])*?[^\s*])\1(?![\p{L}\p{N}*])/gu, "$2")
    .replace(/\uE000(\d+)\uE001/g, (_, i: string) => formulas[Number(i)]);
};
export const plainTitle = (id: string) => texText(unstarred(label(id)));

/** Markdown as plain text, for what is read aloud. */
export const plainText = (s: string) => texText(unstarred(s.replace(REF, (_, id: string, w?: string) => w ?? plainTitle(id))));
