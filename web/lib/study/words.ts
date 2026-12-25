// Mathematics as people type it: LaTeX between dollar signs, LaTeX without them, or the symbols
// themselves. Turned into HTML with KaTeX; words stay words.
import katex from "katex";

/** What typing a name and a space gives. */
export const NAMES: Record<string, string> = {
  in: "∈", notin: "∉", subset: "⊂", subseteq: "⊆", supseteq: "⊇", cap: "∩", cup: "∪", emptyset: "∅", setminus: "∖",
  le: "≤", leq: "≤", ge: "≥", geq: "≥", ne: "≠", neq: "≠", cong: "≅", sim: "∼", equiv: "≡", approx: "≈", mid: "∣",
  to: "→", mapsto: "↦", implies: "⇒", iff: "⇔", Rightarrow: "⇒", Leftrightarrow: "⇔", hookrightarrow: "↪", twoheadrightarrow: "↠",
  cdot: "·", times: "×", circ: "∘", oplus: "⊕", otimes: "⊗", rtimes: "⋊", trianglelefteq: "⊴", langle: "⟨", rangle: "⟩",
  forall: "∀", exists: "∃", infty: "∞", sum: "∑", prod: "∏", dots: "…", ldots: "…", inv: "⁻¹",
  alpha: "α", beta: "β", gamma: "γ", delta: "δ", epsilon: "ε", varepsilon: "ε", zeta: "ζ", eta: "η", theta: "θ", lambda: "λ", mu: "μ", nu: "ν", pi: "π", rho: "ρ", sigma: "σ", tau: "τ", phi: "φ", varphi: "φ", chi: "χ", psi: "ψ", omega: "ω",
  Gamma: "Γ", Delta: "Δ", Theta: "Θ", Lambda: "Λ", Sigma: "Σ", Phi: "Φ", Psi: "Ψ", Omega: "Ω",
  Z: "ℤ", N: "ℕ", Q: "ℚ", R: "ℝ", C: "ℂ", F: "𝔽",
};
const SHORT: [string, string][] = [["<=>", "⇔"], ["|->", "↦"], ["->", "→"], ["=>", "⇒"], ["<=", "≤"], [">=", "≥"], ["!=", "≠"], ["^-1", "⁻¹"]];

/** Called at each key: the text with the name just finished turned into its symbol, and the caret after it. */
export function asTyped(text: string, caret: number): { text: string; caret: number } | null {
  const before = text.slice(0, caret);
  if ((before.match(/\$/g)?.length ?? 0) % 2) return null; // between dollars LaTeX stays as it is
  const m = /\\([A-Za-z]+) $/.exec(before);
  if (m && NAMES[m[1]]) {
    const start = before.slice(0, m.index) + NAMES[m[1]] + (m[1] === "inv" || m[1] === "langle" ? "" : " ");
    return { text: start + text.slice(caret), caret: start.length };
  }
  // A short form is turned at the space after it, since "<=" may be on its way to "<=>".
  for (const [form, sign] of SHORT) {
    if (!before.endsWith(`${form} `)) continue;
    const start = `${before.slice(0, -form.length - 1)}${sign} `;
    return { text: start + text.slice(caret), caret: start.length };
  }
  return null;
}

// ── The keyboard ────────────────────────────────────────────────────────────────────────────

/** The signs of the keyboard by what they are for. The first row is always in sight. */
export const COMMON = [..."∈⊆∩∪≤≠≅→↦⇒⇔∀∃·", "⁻¹"];
export const KEYBOARD: [string, string[]][] = [
  ["Sets", [..."∈∉⊂⊆⊇∩∪∖∅"]],
  ["Relations", [..."=≠≤≥≅∼≡≈∣⊴"]],
  ["Arrows and logic", [..."→↦↪↠⇒⇔∀∃"]],
  ["Operations", [..."·×∘⊕⊗⋊∑∏√∞⟨⟩…"]],
  ["Numbers, raised and lowered", [..."ℕℤℚℝℂ𝔽", "⁻¹", ..."²³ⁿ₀₁₂"]],
  ["Greek", [..."αβγδεζηθλμνπρστφχψωΓΔΘΛΣΦΨΩ"]],
];
/** Forms with places to fill: the caret goes to the bar. */
export const FORMS: { name: string; show: string; tex: string }[] = [
  { name: "Fraction", show: "\\frac{a}{b}", tex: "\\frac{|}{}" },
  { name: "Raised", show: "x^{n}", tex: "|^{}" },
  { name: "Lowered", show: "x_{i}", tex: "|_{}" },
  { name: "Root", show: "\\sqrt{x}", tex: "\\sqrt{|}" },
  { name: "Sum", show: "\\sum_{i=1}^{n}", tex: "\\sum_{|}^{} " },
  { name: "Matrix", show: "\\begin{pmatrix}a&b\\\\c&d\\end{pmatrix}", tex: "\\begin{pmatrix} | & \\\\ & \\end{pmatrix}" },
];
const nameOf = new Map(Object.entries(NAMES).reverse().map(([name, sign]) => [sign, name]));
/** How a sign may be typed. */
export const typedAs = (sign: string) => (nameOf.has(sign) ? `\\${nameOf.get(sign)}` : (SHORT.find(([, s]) => s === sign)?.[0] ?? ""));

/** The signs a question uses, from its LaTeX: they are likely in the answer. */
export function signsIn(text: string): string[] {
  const names = new Set([...text.matchAll(/\\([A-Za-z]+)/g)].map((m) => m[1]));
  const found = KEYBOARD.flatMap(([, signs]) => signs).filter((s) => s !== "=" && s !== "…" && (text.includes(s) || Object.entries(NAMES).some(([n, sign]) => sign === s && names.has(n))));
  for (const m of text.matchAll(/\\mathbb\s*\{?([ZNQRCF])/g)) found.push(NAMES[m[1]]);
  if (/\^\{?-1/.test(text)) found.push("⁻¹");
  return [...new Set(found)].slice(0, 16);
}

const TEX: Record<string, string> = {
  "⊴": "\\trianglelefteq ", "⋊": "\\rtimes ", "↪": "\\hookrightarrow ", "↠": "\\twoheadrightarrow ", "∖": "\\setminus ", "⟨": "\\langle ", "⟩": "\\rangle ", "…": "\\dots ", "∣": "\\mid ", "⇔": "\\Leftrightarrow ", "⇒": "\\Rightarrow ", "𝔽": "\\mathbb F ", "√": "\\surd ", "′": "'", "∼": "\\sim ", "≅": "\\cong ", "{": "\\lbrace ", "}": "\\rbrace ",
};
const UP: Record<string, string> = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "⁻": "-", "⁺": "+", "ⁿ": "n" };
const DOWN: Record<string, string> = { "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9" };
const toTex = (s: string) => {
  // Braces that belong to ^{…}, _{…} or a command are grouping; any others are the braces of a set.
  const grouped = /\\[A-Za-z]|[\^_]\{/.test(s);
  return s
    .replace(/./gu, (c) => (grouped && (c === "{" || c === "}") ? c : (TEX[c] ?? c)))
    .replace(/[⁰¹²³⁴-⁹⁻⁺ⁿ]+/gu, (m) => `^{${[...m].map((c) => UP[c] ?? c).join("")}}`)
    .replace(/[₀-₉]+/gu, (m) => `_{${[...m].map((c) => DOWN[c] ?? c).join("")}}`)
    .replace(/\^-(\w)/g, "^{-$1}");
};

const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
/** Nobody types a formula this long; a pasted one would hold up the page. */
const LONGEST = 5000;
/**
 * One formula that a reader typed. What cannot be set is shown as it was typed, and nothing in it can
 * break the page, on this device or on another that has the same writing: no size far beyond the
 * text, no endless macros, and no nesting deeper than KaTeX can follow.
 */
export function set(tex: string, displayMode = false): string {
  if (tex.length <= LONGEST) {
    try {
      return katex.renderToString(tex, { throwOnError: false, strict: "ignore", displayMode, errorColor: "currentColor", maxSize: 20, maxExpand: 500 });
    } catch {
      // Shown as it was typed, below.
    }
  }
  return `<span class="katex-error">${esc(tex)}</span>`;
}

const SIGN = "[∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>+\\-*/:|]";
// Short words of English that would otherwise pass for products of elements.
const WORDS = new Set("a i am an as at be by do go he if in is it me my no of on or so to up us we all and any are but can for get has how its let may not now one our out see set the too two use was who why yes".split(" "));
// One character at a time: with longer steps a long word can be cut up in more ways than there is time to try.
const ATOM = /^(?:[A-Za-zα-ωΑ-Ωℤℕℚℝℂ𝔽]|\d|\\(?=[A-Za-z])|[(){}⟨⟩[\],;.…|'′⁰¹²³⁴-⁹⁻⁺ⁿ₀-₉^_]|[∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>+\-*/:])+$/u;
const LOUD = /[⟨⟩∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>^_\\⁰¹²³⁴-⁹⁻⁺ⁿ₀-₉α-ωΑ-Ωℤℕℚℝℂ𝔽]/u;
const ONLY = new RegExp(`^${SIGN}+$`, "u");

/** A piece of mathematics in a text: where it stands, with its marks if it has any, and its LaTeX. */
export interface Piece {
  from: number;
  to: number;
  tex: string;
  display: boolean;
}

/** Finds the runs of mathematics in a line of words. */
function runs(text: string, start = 0): Piece[] {
  const parts = text.split(/(\s+)/);
  const math = parts.map((w) => {
    const bare = w.replace(/[.,;:?!]+$/, "");
    if (!bare || /^\s+$/.test(w)) return null;
    if (ONLY.test(bare) && !/^[-:/|*]$/.test(bare)) return "sign";
    if (!ATOM.test(bare)) return "";
    if (LOUD.test(bare) || /^\|[^|]{1,6}\|$/.test(bare)) return "loud";
    return WORDS.has(bare.toLowerCase()) && bare !== "I" ? "word" : /^\d+$/.test(bare) || bare.replace(/[^A-Za-z]/g, "").length <= 3 ? "quiet" : "";
  });
  const beside = (i: number, by: 2 | -2) => ["sign"].includes(math[i + by] ?? "");
  // A quiet atom is mathematics when it is a single letter other than a and I, or stands beside a sign.
  const is = math.map((m, i) => m === "loud" || m === "sign" || ((m === "quiet" || m === "word") && (beside(i, 2) || beside(i, -2))) || (m === "quiet" && /^(?:[A-Zb-hj-z]|(?!OK|AI|TV|US|UK|IT|AM|PM|MS)[A-Z]{2})$/.test(parts[i].replace(/[.,;:?!]+$/, ""))));
  const out: Piece[] = [];
  let at = start;
  for (let i = 0; i < parts.length; i++) {
    if (!is[i]) {
      at += parts[i].length;
      continue;
    }
    let j = i;
    while (j + 2 < parts.length && is[j + 2] && !/[.,;:?!]$/.test(parts[j]) && !/\n/.test(parts[j + 1])) j += 2;
    const run = parts.slice(i, j + 1).join("");
    const bare = run.replace(/[.,;:?!]+$/, "");
    out.push({ from: at, to: at + bare.length, tex: toTex(bare), display: false });
    at += run.length;
    i = j;
  }
  return out;
}

const MARKED = /(\$\$[\s\S]+?\$\$|\$[^$\n]+?\$|\\\[[\s\S]+?\\\]|\\\([\s\S]+?\\\))/;
/** All the mathematics in a text, marked or not, in order. The field one types in and the text one reads are both set from this. */
export function piecesOf(source: string): Piece[] {
  const out: Piece[] = [];
  let at = 0;
  for (const [n, para] of source.split(/(\n\s*\n)/).entries()) {
    if (n % 2) {
      at += para.length;
      continue;
    }
    for (const [i, s] of para.split(MARKED).entries()) {
      if (i % 2) out.push({ from: at, to: at + s.length, tex: s.replace(/^(\$\$|\$|\\\[|\\\()|(\$\$|\$|\\\]|\\\))$/g, ""), display: /^(\$\$|\\\[)/.test(s) });
      else {
        let from = at;
        for (const l of s.split("\n")) {
          out.push(...runs(l, from));
          from += l.length + 1;
        }
      }
      at += s.length;
    }
  }
  return out;
}
/** A piece as HTML, or null when it is not LaTeX that can be set. */
export function pieceToHtml(p: Pick<Piece, "tex" | "display">): string | null {
  const html = set(p.tex, p.display);
  return html.includes("katex-error") ? null : html;
}

function setWith(text: string, pieces: Piece[], words = esc): string {
  let out = "";
  let at = 0;
  for (const p of pieces) {
    out += words(text.slice(at, p.from)) + set(p.tex, p.display);
    at = p.to;
  }
  return out + words(text.slice(at));
}
/** A part of a text whose pieces are known. It must not cut through one. */
export function sliceToHtml(source: string, pieces: Piece[], from: number, to: number): string {
  const inside = pieces.filter((p) => p.from >= from && p.to <= to).map((p) => {
    // A displayed formula has a line of its own already.
    const line = (at: number) => p.display && at >= from && at < to && source[at] === "\n";
    return { ...p, from: p.from - from - (line(p.from - 1) ? 1 : 0), to: p.to - from + (line(p.to) ? 1 : 0) };
  });
  return setWith(source.slice(from, to), inside, (s) => esc(s).replace(/\n/g, "<br>"));
}
export const wordsToHtml = (source: string): string =>
  source
    .trim()
    .split(/\n\s*\n/)
    .map((para) => `<p>${setWith(para, piecesOf(para), (s) => esc(s).replace(/\n/g, "<br>"))}</p>`)
    .join("");
const line = (text: string) => setWith(text, runs(text));
/** A line of plain text in which mathematics was typed without marks, as the reasons in the library are. */
export const lineToHtml = (s: string) => line(s.replace(/\b([A-Z]) (?:n|cap) ([A-Z])\b/g, "$1 ∩ $2").replace(/<=>/g, "⇔").replace(/\|->/g, "↦").replace(/->/g, "→").replace(/<=/g, "≤").replace(/>=/g, "≥"));
export const hasMath = (source: string) => wordsToHtml(source).includes('class="katex"');
