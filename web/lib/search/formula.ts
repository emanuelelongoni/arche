// Formulas as the search sees them. What stands in the library is LaTeX. What somebody types may be LaTeX too,
// or "x^2+y^2=z^2", or signs copied from a page. All become one row of signs, without what only sets the type.
import { fold } from "./words";

const SIGN: Record<string, string> = {
  leq: "≤", le: "≤", leqslant: "≤", geq: "≥", ge: "≥", geqslant: "≥", neq: "≠", ne: "≠", lt: "<", gt: ">", ll: "<", gg: ">",
  // Whether two things are equal, isomorphic or congruent is often written in more than one way.
  cong: "=", equiv: "=", simeq: "=", approx: "~", sim: "~", asymp: "~",
  in: "∈", ni: "∈", notin: "∉", subset: "⊆", subseteq: "⊆", subsetneq: "⊆", supseteq: "⊇", supset: "⊇", trianglelefteq: "⊴", triangleleft: "⊴", unlhd: "⊴", lhd: "⊴",
  cap: "∩", bigcap: "∩", cup: "∪", bigcup: "∪", setminus: "∖", emptyset: "∅", varnothing: "∅", times: "×", rtimes: "⋊", ltimes: "⋊", otimes: "⊗", oplus: "⊕", bigoplus: "⊕", bigotimes: "⊗", wedge: "∧", vee: "∨", lor: "∨", land: "∧",
  to: "→", rightarrow: "→", longrightarrow: "→", mapsto: "↦", hookrightarrow: "→", twoheadrightarrow: "→", leftarrow: "←", implies: "⇒", Rightarrow: "⇒", iff: "⇔", Leftrightarrow: "⇔", leftrightarrow: "⇔",
  forall: "∀", exists: "∃", neg: "¬", lnot: "¬", infty: "∞", partial: "∂", nabla: "∇", int: "∫", iint: "∫", oint: "∫", sum: "∑", prod: "∏", sqrt: "√", mid: "|", vert: "|", lvert: "|", rvert: "|", Vert: "|", lVert: "|", rVert: "|", nmid: "∤",
  langle: "⟨", rangle: "⟩", lbrace: "{", rbrace: "}", pm: "±", circ: "∘", ast: "∗", star: "∗", dots: "…", ldots: "…", cdots: "…", vdots: "…", ddots: "…", prime: "′", colon: ":", perp: "⊥", ell: "l", dagger: "∗",
  varphi: "φ", phi: "φ", varepsilon: "ε", epsilon: "ε", vartheta: "θ", varrho: "ρ", alpha: "α", beta: "β", gamma: "γ", delta: "δ", zeta: "ζ", eta: "η", theta: "θ", iota: "ι", kappa: "κ", lambda: "λ", mu: "μ", nu: "ν", xi: "ξ", pi: "π", rho: "ρ", sigma: "σ", tau: "τ", upsilon: "υ", chi: "χ", psi: "ψ", omega: "ω",
  Gamma: "Γ", Delta: "Δ", Theta: "Θ", Lambda: "Λ", Xi: "Ξ", Pi: "Π", Sigma: "Σ", Phi: "Φ", Psi: "Ψ", Omega: "Ω", binom: "binom", tbinom: "binom", dbinom: "binom", choose: "binom",
};
/** Commands that only say how something looks. */
const LOOKS = new Set("left right big Big bigl bigr Bigl Bigr bigg Bigg biggl biggr middle mathbb mathbf mathrm mathcal mathfrak mathsf mathit mathscr operatorname text textbf textit displaystyle textstyle limits nolimits quad qquad cdot bar hat tilde overline widetilde widehat vec dot underline boldsymbol bmod pmod mod begin end hspace vspace phantom blacksquare square tag label nonumber hline rm bf it".split(" "));
const PLAIN: Record<string, string> = {
  "≡": "=", "≅": "=", "≃": "=", "≈": "~", "∼": "~", "⩽": "≤", "⩾": "≥", "⊂": "⊆", "⊃": "⊇", "◁": "⊴", "⊲": "⊴", "∣": "|", "⟶": "→", "⇔": "⇔", "⟺": "⇔", "⟹": "⇒", "ϕ": "φ", "ϵ": "ε", "ϑ": "θ", "*": "", "·": "", "⋅": "", "−": "-", "–": "-", "ℤ": "Z", "ℚ": "Q", "ℝ": "R", "ℂ": "C", "ℕ": "N", "𝔽": "F", "ℍ": "H", "ℙ": "P", "'": "′", "⋯": "…", "ℓ": "l", "∅": "∅", "\\": "∖",
};
const UP: Record<string, string> = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "⁻": "-", "ⁿ": "n", "ᵖ": "p", "ᵏ": "k", "ᵐ": "m", "ˣ": "x", "⁺": "+", "ᵀ": "T" };
const DOWN: Record<string, string> = { "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9", "ₙ": "n", "ᵢ": "i", "ⱼ": "j", "ₖ": "k", "ₘ": "m", "ₚ": "p", "₊": "+", "₋": "-" };
/** Words that stand in formulas. Somebody who types without LaTeX writes them bare. */
const NAMES = new Set("ker im img det tr dim rank rk sin cos tan cot sec exp log ln lim limsup liminf sup inf max min gcd lcm hom end aut inn gal gl sl so su psl pgl sp sgn sign deg char ord stab orb fix syl coker span id mod arg re res ext tor vol spec binom arctan arcsin sinh cosh tanh".split(" "));
/** The same thing under two names. */
const SAME: Record<string, string> = { img: "im", rk: "rank", ln: "log", sign: "sgn" };
const TYPED: Record<string, string> = { sum: "∑", int: "∫", integral: "∫", prod: "∏", sqrt: "√", infinity: "∞", inf: "∞", infty: "∞", pi: "π", in: "∈", cap: "∩", cup: "∪", phi: "φ", alpha: "α", beta: "β", gamma: "γ", lambda: "λ", mu: "μ", sigma: "σ", theta: "θ", epsilon: "ε", eps: "ε", delta: "δ", omega: "ω", cong: "=", equiv: "=", subset: "⊆", times: "×", oplus: "⊕", otimes: "⊗", forall: "∀", exists: "∃", leq: "≤", geq: "≥", neq: "≠", to: "→" };

/** The signs of a formula in LaTeX or in plain text, in their order. Names such as "ker" are one sign. */
export function signs(source: string): string[] {
  const out: string[] = [];
  const s = source
    .replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹⁻⁺ⁿᵖᵏᵐˣᵀ]+/g, (m) => `^${[...m].map((c) => UP[c]).join("")} `)
    .replace(/[₀-₉ₙᵢⱼₖₘₚ₊₋]+/g, (m) => `_${[...m].map((c) => DOWN[c]).join("")} `)
    .replace(/\\(?:begin|end)\{\w+\*?\}/g, " ")
    .replace(/<=>/g, "⇔").replace(/<=|=</g, "≤").replace(/>=/g, "≥").replace(/!=/g, "≠").replace(/->/g, "→").replace(/=>/g, "⇒").replace(/(?<=[\p{L}\d)])\|\|(?=[\p{L}\d(])/gu, "| |").replace(/\|\||\\\||[‖∥]/g, "|").replace(/==+/g, "=")
    .replace(/(\p{L}|\d|\)|\}|\s)\*(?=\p{L}|\d|\(|\s)/gu, "$1 ")
    // "Z/m x Z/n": an x with room on both sides, between groups or numbers, is a times.
    .replace(/(?<=[A-Z0-9)}]\w*) x (?=[A-Z0-9(\\])/g, " × ")
    .replace(/\.\.\.+/g, "…");
  const fraction = (at: number): number => {
    // \frac ab and \frac{…}{…} are both numerator / denominator.
    const one = (i: number): [string, number] => {
      while (s[i] === " ") i++;
      if (s[i] !== "{") return s[i] === "\\" ? ((m) => [m, i + m.length] as [string, number])(/^\\[A-Za-z]+/.exec(s.slice(i))?.[0] ?? s[i]) : [s[i] ?? "", i + 1];
      let deep = 0;
      for (let j = i; j < s.length; j++) {
        if (s[j] === "{" && s[j - 1] !== "\\") deep++;
        else if (s[j] === "}" && s[j - 1] !== "\\" && --deep === 0) return [s.slice(i + 1, j), j + 1];
      }
      return [s.slice(i + 1), s.length];
    };
    const [top, a] = one(at);
    const [below, b] = one(a);
    out.push(...signs(top), "/", ...signs(below));
    return b;
  };
  for (let i = 0; i < s.length; ) {
    const c = s[i];
    if (c === "\\") {
      const name = /^[A-Za-z]+/.exec(s.slice(i + 1))?.[0];
      if (!name) {
        if (s[i + 1] === "{" || s[i + 1] === "}") out.push(s[i + 1]);
        i += 2;
        continue;
      }
      i += 1 + name.length;
      if (/^[td]?frac$/.test(name)) i = fraction(i);
      else if (/^(?:operatorname|mathrm|text|textit|mathsf|mathbf|mathcal|mathfrak|mathscr|mathbb)$/.test(name)) {
        const word = /^\s*\*?\s*(?:\{([^{}]*)\}|(\w))/.exec(s.slice(i));
        if (word) {
          i += word[0].length;
          const inside = (word[1] ?? word[2]).trim();
          if (inside.length === 1) out.push(inside);
          else if (/^[A-Za-z]+$/.test(inside)) out.push(SAME[inside.toLowerCase()] ?? inside.toLowerCase());
          // Words between formulas are found as words.
        }
      } else if (name === "pmod" || name === "bmod" || name === "mod") out.push("mod");
      else if (SIGN[name]) out.push(SIGN[name]);
      else if (!LOOKS.has(name)) out.push(SAME[name.toLowerCase()] ?? (name.length === 1 ? name : name.toLowerCase()));
      continue;
    }
    if (/\d/.test(c)) {
      const n = /^\d+/.exec(s.slice(i))![0];
      out.push(n);
      i += n.length;
      continue;
    }
    if (/[A-Za-z]/.test(c)) {
      const run = /^[A-Za-z]+/.exec(s.slice(i))![0];
      i += run.length;
      const small = run.toLowerCase();
      if (run.length > 1 && NAMES.has(small)) out.push(SAME[small] ?? small);
      else if (run.length > 1 && TYPED[small]) out.push(TYPED[small]);
      else out.push(...run);
      continue;
    }
    i++;
    if (/[\s{}_$&,.;~!?]/.test(c)) continue;
    const sign = PLAIN[c] ?? c;
    if (sign) out.push(sign);
  }
  return out;
}

const LETTER = /^[\p{L}]$/u;
/** Rows of two and three signs, as written and with the letters by the order in which they come, so that a^2+b^2 is found by x^2+y^2. */
export function pieces(row: string[]): string[] {
  const out: string[] = [];
  for (let i = 0; i < row.length; i++) {
    for (const n of [2, 3, 4]) {
      if (i + n > row.length) break;
      const part = row.slice(i, i + n);
      if (n < 4) out.push(`$${part.join(" ")}`);
      if (n < 3) continue;
      const seen: string[] = [];
      out.push(`~${part.map((x) => (LETTER.test(x) ? ((at) => (at < 0 ? `?${seen.push(x)}` : `?${at + 1}`))(seen.indexOf(x)) : x)).join(" ")}`);
    }
  }
  return out;
}

const MATH = /\$\$([\s\S]+?)\$\$|\$([^$]+?)\$/g;
export const formulasIn = (md: string) => [...md.matchAll(MATH)].map((m) => m[1] ?? m[2]);
export const withoutFormulas = (md: string) => md.replace(MATH, " ");

/** "S_3", "GL_n", "\mathbb F_7" as somebody types them: s3, gln, f7. */
export function shortNames(formula: string): string[] {
  const plain = formula.replace(/\\(?:operatorname|math\w+)\s*\{?\s*(\w+)\s*\}?/g, "$1").replace(/[₀-₉]+/g, (m) => `_{${[...m].map((c) => DOWN[c]).join("")}}`);
  return [...plain.matchAll(/(?<![A-Za-z\\])([A-Za-z]{1,3})_(?:\{(\w{1,3})\}|(\w))/g)].map((m) => fold(m[1] + (m[2] ?? m[3])));
}

/** Two letters that are a word, and not a product of two things. */
const SHORT = new Set("is of to in it an or if by we no do my so as at on be go he me up us vs".split(" "));
const MATHY = /[\\^_=+<>|≤≥≠≡≅≈∈⊆⊂∩∪→↦⇒⇔∀∃∑∏∫√∞×⋊⊗⊕∂∇²³ⁿ¹⁻‖~]|\d\s*[-/]\s*\d|\b\p{L}\s*\/\s*\p{L}|\p{L}\s*\(\s*\p{L}\s*\)|[ℤℚℝℂℕ𝔽]/u;
/** Takes a question apart into its words and its formulas. */
export function partsOf(asked: string): { text: string; formulas: string[] } {
  const formulas = formulasIn(asked);
  let rest = withoutFormulas(asked);
  if (!MATHY.test(rest)) return { text: rest, formulas };
  // A word of the language ends a formula; a name such as "ker" or "\operatorname{im}" does not.
  const text: string[] = [];
  let run: string[] = [];
  const close = () => {
    const f = run.join(" ").trim();
    run = [];
    if (MATHY.test(f)) formulas.push(f);
    else text.push(f);
  };
  rest = rest.replace(/\\(?:operatorname|mathrm|text)\s*\{\s*(\w+)\s*\}/g, "\\$1 ");
  const bareOf = (w = "") => w.replace(/^[("'“]+|[)"'”,.;:?!]+$/g, "");
  const isWord = (w: string) => /^\p{L}[\p{L}'’-]+$/u.test(w) && (w.length > 2 || SHORT.has(w.toLowerCase())) && !NAMES.has(w.toLowerCase()) && !/^[A-Z]{2,3}$/.test(w);
  const all = rest.split(/\s+/);
  all.forEach((w, i) => {
    const bare = bareOf(w);
    const next = bareOf(all[i + 1]);
    const sign = TYPED[bare.toLowerCase()];
    // "by" in "ax + by = c" is a product, and "in" in "a + b in the ring" is a word.
    const product = bare.length === 2 && /[+\-*/=<>]$/.test(all[i - 1] ?? "") && !isWord(next);
    const inside = sign && (/[∑∫∏√π]/.test(sign) || (run.length && !(isWord(next) && !TYPED[next.toLowerCase()])));
    if (isWord(bare) && !product && !inside) {
      close();
      text.push(w);
    } else run.push(w);
  });
  close();
  return { text: text.join(" "), formulas };
}
