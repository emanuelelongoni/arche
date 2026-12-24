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
const set = (tex: string, displayMode = false) => katex.renderToString(tex, { throwOnError: false, strict: "ignore", displayMode, errorColor: "currentColor" });

const SIGN = "[∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>+\\-*/:|]";
// Short words of English that would otherwise pass for products of elements.
const WORDS = new Set("a i am an as at be by do go he if in is it me my no of on or so to up us we all and any are but can for get has how its let may not now one our out see set the too two use was who why yes".split(" "));
const ATOM = /^(?:[A-Za-zα-ωΑ-Ωℤℕℚℝℂ𝔽]{1,3}|\d+|\\[A-Za-z]+|[(){}⟨⟩[\],;.…|'′⁰¹²³⁴-⁹⁻⁺ⁿ₀-₉^_]|[∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>+\-*/:])+$/u;
const LOUD = /[⟨⟩∈∉⊂⊆⊇∩∪∅∖≤≥≠≅∼≡≈∣→↦⇒⇔↪↠·×∘⊕⊗⋊⊴∀∃∞∑∏√=<>^_\\⁰¹²³⁴-⁹⁻⁺ⁿ₀-₉α-ωΑ-Ωℤℕℚℝℂ𝔽]/u;
const ONLY = new RegExp(`^${SIGN}+$`, "u");

/** Finds the runs of mathematics in a line of words. */
function line(text: string): string {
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
  let out = "";
  for (let i = 0; i < parts.length; i++) {
    if (!is[i]) {
      out += esc(parts[i]);
      continue;
    }
    let j = i;
    while (j + 2 < parts.length && is[j + 2] && !/[.,;:?!]$/.test(parts[j]) && !/\n/.test(parts[j + 1])) j += 2;
    const run = parts.slice(i, j + 1).join("");
    const tail = /[.,;:?!]+$/.exec(run)?.[0] ?? "";
    out += set(toTex(tail ? run.slice(0, -tail.length) : run)) + esc(tail);
    i = j;
  }
  return out;
}

export function wordsToHtml(source: string): string {
  return source
    .trim()
    .split(/\n\s*\n/)
    .map((para) => {
      const html = para
        .split(/(\$\$[\s\S]+?\$\$|\$[^$\n]+?\$|\\\[[\s\S]+?\\\]|\\\([\s\S]+?\\\))/)
        .map((s, i) => (i % 2 ? set(s.replace(/^(\$\$|\$|\\\[|\\\()|(\$\$|\$|\\\]|\\\))$/g, ""), /^(\$\$|\\\[)/.test(s)) : s.split("\n").map(line).join("<br>")))
        .join("");
      return `<p>${html}</p>`;
    })
    .join("");
}
/** A line of plain text in which mathematics was typed without marks, as the reasons in the library are. */
export const lineToHtml = (s: string) => line(s.replace(/\b([A-Z]) (?:n|cap) ([A-Z])\b/g, "$1 ∩ $2").replace(/<=>/g, "⇔").replace(/\|->/g, "↦").replace(/->/g, "→").replace(/<=/g, "≤").replace(/>=/g, "≥"));
export const hasMath = (source: string) => wordsToHtml(source).includes('class="katex"');
