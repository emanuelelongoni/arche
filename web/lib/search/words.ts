// Words as the search sees them: the same for what stands in the library and for what somebody types.
// No imports, so that the browser can use it too.

/** Small letters, without accents. */
export const fold = (s: string) =>
  s
    .replace(/[–—‐‑−]/g, "-")
    .replace(/[’‘]/g, "'")
    .replace(/ø/gi, "o")
    .replace(/ß/g, "ss")
    .replace(/ł/gi, "l")
    .normalize("NFD")
    .replace(/\p{M}/gu, "")
    .toLowerCase();

/** Plurals and forms that no rule finds. */
const ODD: Record<string, string> = {
  matrices: "matrix", vertices: "vertex", indices: "index", simplices: "simplex", axes: "axis", lemmata: "lemma", radii: "radius", bases: "basis", loci: "locus", tori: "torus",
  maxima: "maximum", minima: "minimum", extrema: "extremum", extremal: "extremum", suprema: "supremum", infima: "infimum", automata: "automaton", polyhedra: "polyhedron",
  centre: "center", centres: "center", fibre: "fiber", fibres: "fiber", metre: "meter", series: "series", continuous: "continu", continuity: "continu", continuously: "continu",
  differentiable: "differenti", differentiability: "differenti", differentiation: "differenti", differentiate: "differenti", proof: "proof", prove: "proof", proves: "proof", proving: "proof", proven: "proof", proved: "proof",
  children: "child", men: "man", women: "woman", people: "person", dice: "die", halves: "half", halving: "half", this: "this", thus: "thus", its: "its", always: "always", perhaps: "perhaps", yes: "yes", less: "less", ring: "ring", rings: "ring", string: "string", strings: "string",
};

const known = new Map<string, string>();
/** One form for the forms of a word. British and American spellings are one, and so are "convergent" and "converges". */
export function stem(w: string): string {
  let s = known.get(w);
  if (s === undefined) {
    s = Object.hasOwn(ODD, w) ? ODD[w] : cut(w);
    if (known.size < 200_000) known.set(w, s);
  }
  return s;
}
function cut(w: string): string {
  if (w.length < 4 || /\d/.test(w)) return w;
  let s = w
    .replace(/^(colo|neighbo|behavio|favo|hono|labo)ur/, "$1r")
    .replace(/([a-z]{3})is(e|es|ed|ing|er|ers|able|ability|ation|ations)$/, "$1iz$2");
  if (/ies$/.test(s) && s.length > 4) s = s.slice(0, -3) + "y";
  else if (/(?:ss|sh|ch|x|zz)es$/.test(s)) s = s.slice(0, -2);
  else if (/[^sui]s$/.test(s)) s = s.slice(0, -1);
  else if (/[^s]is$|us$/.test(s)) return s;
  if (/iz(?:e|ed|ing|able|ability|ation)$/.test(s)) return s.replace(/iz\w+$/, "iz");
  s = s
    .replace(/morph(?:ic|ism)$/, "morph")
    .replace(/^(in|sur|bi)ject(?:ion|ive|ivity|ively)$/, "$1ject")
    .replace(/(symmetr|geometr|cyclicit|topolog)(?:y|ic|ical)$/, "$1")
    .replace(/(converg|diverg|depend|exist|equival)(?:ence|ent|ency|e|ently)$/, "$1")
    .replace(/(commutat|associat|transit|distribut|project|connect|effect)ivity$/, "$1ive")
    .replace(/([ai])bility$/, "$1ble")
    .replace(/(\w{4})ness$/, "$1")
    .replace(/(\w{4})ly$/, "$1");
  const rest = /^(\w{3,})(?:ing|ed)$/.exec(s);
  if (rest && /[aeiouy]/.test(rest[1]) && !/(?:ee|th|pr|spr)$/.test(rest[1])) s = rest[1].replace(/([bdgmnprt])\1$/, "$1");
  return s.length > 4 ? s.replace(/e$/, "") : s;
}

const WORD = /[\p{L}\p{N}]+/gu;
/** The words of a text, each in its one form. "non-abelian", "non abelian" and "nonabelian" are one, and "abelian" is in them, if `both`. */
export function words(text: string, both = true): string[] {
  const out: string[] = [];
  const all = fold(text).replace(/'s\b/g, "").replace(/s'(?=\s|$)/g, "s").replace(/\bnon[- ](?=[a-z]{4})/g, "non").match(WORD) ?? [];
  for (const w of all) {
    out.push(stem(w));
    if (both && w.length > 8 && w.startsWith("non")) out.push(stem(w.slice(3)));
  }
  return out;
}

/** Words that say how somebody asks, not what about. */
const SMALL = new Set(
  "a an the of in on at to for from by with and or is are was were be been being do does did doing can could should would will shall may might must what which who whom whose why how when where that this these those there here it its as if then than so such i you we they he she me my your our us not no any some all about into between vs versus via have has had get gets give gives given please show me tell explain find help understand need want way ways really actually exactly just also only ever same intuition intuitive intuitively meaning mean means important importance care explanation explained think clearly simply easily really very someone somebody anyone favourite favorite according etc often still else even"
    .split(" ")
    .map(stem),
);
export const isSmall = (w: string) => SMALL.has(w);

/** How many letters must change to come from one word to another, or more than `most`. Two that changed places are one change. */
export function distance(a: string, b: string, most: number): number {
  if (Math.abs(a.length - b.length) > most) return most + 1;
  let before: number[] = [];
  let last = Array.from({ length: b.length + 1 }, (_, j) => j);
  for (let i = 1; i <= a.length; i++) {
    const row = [i];
    let least = i;
    for (let j = 1; j <= b.length; j++) {
      const same = a[i - 1] === b[j - 1];
      let d = Math.min(last[j] + 1, row[j - 1] + 1, last[j - 1] + (same ? 0 : 1));
      if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) d = Math.min(d, before[j - 2] + 1);
      row.push(d);
      if (d < least) least = d;
    }
    if (least > most) return most + 1;
    [before, last] = [last, row];
  }
  return last[b.length];
}
