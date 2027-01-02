import { plainText } from "../../render";
import { atomHead, titled } from "../../repo";
import { listed } from "../../subjectKeys";
import type { Sign } from "../data";
import { LEFT_OUT } from "./hinge";

/** The fonts that the formulas of the library are set in. */
type Font = Sign["font"];
/** A sign as it is printed, its font, how it is written in TeX, and how it is called: by its look where it means different things in different entries. A command of TeX stands alone, without the letters of a longer one. */
export const SIGNS: [string, Font, string[], string][] = [
  ["=", "Main", ["="], "equals"],
  ["+", "Main", ["+"], "plus"],
  ["−", "Main", ["-"], "minus"],
  ["<", "Main", ["<", "\\lt"], "less than"],
  ["≤", "Main", ["\\le", "\\leq"], "at most"],
  ["≥", "Main", ["\\ge", "\\geq"], "at least"],
  ["≠", "Main", ["\\ne", "\\neq"], "is not"],
  ["≡", "Main", ["\\equiv"], "congruent"],
  ["≅", "Main", ["\\cong"], "isomorphic"],
  ["∼", "Main", ["\\sim"], "tilde"],
  ["≈", "Main", ["\\approx"], "double tilde"],
  ["∈", "Main", ["\\in"], "element of"],
  ["∉", "Main", ["\\notin"], "not an element of"],
  ["⊆", "Main", ["\\subseteq"], "part of"],
  ["∪", "Main", ["\\cup", "\\bigcup"], "union"],
  ["∩", "Main", ["\\cap", "\\bigcap"], "intersection"],
  ["∅", "AMS", ["\\varnothing", "\\emptyset"], "empty set"],
  ["∖", "Main", ["\\setminus"], "without"],
  ["{ }", "Main", ["\\{", "\\lbrace"], "braces"],
  ["⟨ ⟩", "Main", ["\\langle"], "angle brackets"],
  ["⌊ ⌋", "Main", ["\\lfloor"], "rounded down"],
  ["∥", "Main", ["\\|", "\\lVert", "\\Vert"], "norm"],
  ["∣", "Main", ["\\mid"], "upright bar"],
  ["→", "Main", ["\\to", "\\rightarrow", "\\longrightarrow", "\\xrightarrow"], "arrow"],
  ["↦", "Main", ["\\mapsto", "\\longmapsto"], "is sent to"],
  ["⇒", "Main", ["\\Rightarrow", "\\Longrightarrow", "\\implies"], "implies"],
  ["⇔", "Main", ["\\iff", "\\Leftrightarrow", "\\Longleftrightarrow"], "if and only if"],
  ["⊢", "Main", ["\\vdash"], "proves"],
  ["⊨", "Main", ["\\models"], "makes true"],
  ["¬", "Main", ["\\neg", "\\lnot"], "not"],
  ["∧", "Main", ["\\wedge", "\\land", "\\bigwedge"], "wedge"],
  ["∨", "Main", ["\\vee", "\\lor", "\\bigvee"], "vee"],
  ["∀", "Main", ["\\forall"], "for all"],
  ["∃", "Main", ["\\exists"], "there is"],
  ["⊥", "Main", ["\\perp", "\\bot"], "perpendicular, or bottom"],
  ["∑", "Size2", ["\\sum"], "sum"],
  ["∏", "Size2", ["\\prod"], "product"],
  ["∫", "Size2", ["\\int"], "integral"],
  ["√", "Size1", ["\\sqrt"], "root"],
  ["∞", "Main", ["\\infty"], "infinity"],
  ["∂", "Main", ["\\partial"], "boundary, or partial derivative"],
  ["∇", "Main", ["\\nabla"], "nabla"],
  ["⋅", "Main", ["\\cdot"], "dot"],
  ["×", "Main", ["\\times"], "times"],
  ["/", "Main", ["/"], "over"],
  ["±", "Main", ["\\pm"], "plus or minus"],
  ["∘", "Main", ["\\circ"], "after"],
  ["∗", "Main", ["*", "\\ast"], "star"],
  ["⊕", "Main", ["\\oplus", "\\bigoplus"], "circled plus"],
  ["⊗", "Main", ["\\otimes", "\\bigotimes"], "circled times"],
  ["⋊", "AMS", ["\\rtimes"], "semidirect product"],
  ["⊴", "AMS", ["\\trianglelefteq"], "normal subgroup of"],
  ["!", "Main", ["!"], "factorial"],
  ["ℓ", "Main", ["\\ell"], "ell"],
  ["ℵ", "Main", ["\\aleph"], "aleph"],
  ["℘", "Main", ["\\wp"], "Weierstrass p"],
  ["N", "AMS", ["\\mathbb N"], "natural numbers"],
  ["Z", "AMS", ["\\mathbb Z"], "integers"],
  ["Q", "AMS", ["\\mathbb Q"], "rational numbers"],
  ["R", "AMS", ["\\mathbb R"], "real numbers"],
  ["C", "AMS", ["\\mathbb C"], "complex numbers"],
  ["H", "AMS", ["\\mathbb H"], "blackboard H"],
  ["π", "Math", ["\\pi"], "pi"],
  ["φ", "Math", ["\\varphi", "\\phi"], "phi"],
  ["ε", "Math", ["\\varepsilon", "\\epsilon"], "epsilon"],
  ["δ", "Math", ["\\delta"], "delta"],
  ["λ", "Math", ["\\lambda"], "lambda"],
  ["σ", "Math", ["\\sigma"], "sigma"],
  ["ζ", "Math", ["\\zeta"], "zeta"],
  ["χ", "Math", ["\\chi"], "chi"],
  ["ω", "Math", ["\\omega"], "omega"],
  ["Δ", "Main", ["\\Delta"], "capital delta"],
  ["Γ", "Main", ["\\Gamma"], "capital gamma"],
  ["Ω", "Main", ["\\Omega"], "capital omega"],
];
const TITLES = 5;
const LONGEST = 46;
/** Notions and examples. The titles of statements are left to other faces: alone they often say more than is proved. */
const KINDS = new Set(["definition", "example", "construction"]);
/** Titles that mislead, or say nothing, where nothing stands beside them. */
const ALONE = new Set(["logic.compact.eg-characteristics", "ring.gcd.ipd", "cat.partners.eg-all-sets", "mod.lost.eg-clock"]);

/** The signs in the formulas of a text, each with how often it stands there. Words within a formula are no signs, a sign that is struck out is another one, and a small circle above is no composition. */
export function signsIn(text: string) {
  const of = new Map<string, number>();
  const maths = (text.match(/\$\$[\s\S]+?\$\$|\$[^$]+\$/g) ?? []).join(" ").replace(/\\(?:text|operatorname|mathrm|tag|label|begin|end)\*?\s*\{[^}]*\}/g, " ").replace(/\\not\s*(?:\\[a-zA-Z]+|[^\sA-Za-z\\])|\^\s*(?:\\circ(?![a-zA-Z])|\{\s*\\circ\s*\})/g, " ");
  for (const m of maths.matchAll(/\\mathbb\s*(?:\{\s*([A-Z])\s*\}|([A-Z]))|\\[a-zA-Z]+|\\[^a-zA-Z]|[^\sA-Za-z0-9]/g)) {
    const sign = m[1] ?? m[2] ? `\\mathbb ${m[1] ?? m[2]}` : m[0];
    of.set(sign, (of.get(sign) ?? 0) + 1);
  }
  return of;
}
const times = (of: Map<string, number>, tex: string[]) => tex.reduce((sum, t) => sum + (of.get(t) ?? 0), 0);

/** Every sign with the number of entries that use it, and some in which it does most of the work. */
export function signs() {
  const many = SIGNS.map(() => 0);
  const best = SIGNS.map(() => [] as { id: string; title: string; share: number }[]);
  for (const a of titled()) {
    if (a.id.startsWith("x.") || !listed(a.id.split(".")[0])) continue;
    const body = atomHead(a.id)?.body;
    if (!body) continue;
    const of = signsIn(body);
    const all = [...of.values()].reduce((x, y) => x + y, 0);
    const title = plainText(a.title).replace(/\s+/g, " ").trim();
    const good = KINDS.has(a.kind) && !a.title.includes("$") && title.length <= LONGEST && /^\p{Lu}[\p{Script=Latin} ,'’-]+$/u.test(title) && !/ \p{L}$/u.test(title) && !LEFT_OUT.has(a.id) && !ALONE.has(a.id);
    SIGNS.forEach(([, , tex], i) => {
      const n = times(of, tex);
      if (!n) return;
      many[i]++;
      if (good) best[i].push({ id: a.id, title, share: n / (all + 12) });
    });
  }
  // The rarest sign chooses first, and no entry stands under two.
  const taken = new Set<string>();
  const out: (Sign | null)[] = SIGNS.map(() => null);
  for (const i of SIGNS.map((_, i) => i).sort((a, b) => many[a] - many[b])) {
    const families = new Set<string>();
    const of: Sign["of"] = [];
    for (const { id, title } of best[i].sort((a, b) => b.share - a.share || a.id.localeCompare(b.id))) {
      const family = id.split(".").slice(0, 2).join(".");
      if (taken.has(title) || families.has(family)) continue;
      taken.add(title);
      families.add(family);
      if (of.push([id, title]) === TITLES) break;
    }
    const [sign, font, , name] = SIGNS[i];
    if (of.length > 1) out[i] = { sign, font, name, many: many[i], of };
  }
  return { signs: out.filter((s) => s !== null) };
}
