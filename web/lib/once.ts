// A link without words of its own shows the name of what it leads to. Where the sentence has just said that name,
// or a part of it, the reader would see it twice: "In every integral domain Integral domain, …".

/** Words, each followed by one space, and then a link without words of its own. */
const AFTER = /(?<![\p{L}'’–-])((?:[\p{L}][\p{L}'’–-]* ){1,8})\[\[([A-Za-z][\w-]*\.[\w.-]+)\]\]/gu;
/** After these a name is expected: "the order of [[…]]". */
const LEADS = new Set("a an the this that these those each every any some no its their our by in of on at to from for with without under over into onto within through via as is are was be been being and or nor but not if when where while since because so then thus hence than like unlike between among against before after see use uses using used apply applies applying call calls cite cites follow follows need needs give gives say says prove proves show shows both also only just even case what which who whose how why inside outside above below near behind beside about except per".split(" "));

const bare = (w: string) => {
  const s = w.toLowerCase().normalize("NFD").replace(/[^a-z]/g, "");
  return s.length > 3 && s.endsWith("ies") ? `${s.slice(0, -3)}y` : s.length > 3 && !s.endsWith("ss") ? s.replace(/s$/, "") : s;
};
const wordsOf = (s: string) => s.split(/[\s–-]+/).map(bare).filter(Boolean);

/** Whether the text up to here has opened a bracket and not closed it. */
const inBrackets = (s: string) => {
  const t = s.slice(s.lastIndexOf("\n\n") + 1);
  return t.lastIndexOf("(") > t.lastIndexOf(")");
};

/**
 * Where the words before a link are its whole name, they become the link. Where they are a part of the name,
 * the name goes into brackets: "the polynomial ring (Polynomials in an arbitrary set of variables)".
 */
export function once(md: string, nameOf: (id: string) => string | null): string {
  if (!md.includes("[[")) return md;
  return md.replace(AFTER, (whole, before: string, id: string, at: number) => {
    const name = nameOf(id);
    if (!name || name === id) return whole;
    const said = before.trimEnd().split(" ");
    if (LEADS.has(said.at(-1)!.toLowerCase())) return whole;
    const title = wordsOf(name);
    if (!name.includes("$"))
      for (let k = 1; k <= said.length; k++) {
        const last = said.slice(-k);
        if (wordsOf(last.join(" ")).join(" ") === title.join(" ")) return `${said.slice(0, -k).map((w) => `${w} `).join("")}[[${id}|${last.join(" ")}]]`;
      }
    const [word] = wordsOf(said.at(-1)!).slice(-1);
    if (!word || word.length < 4 || !title.includes(word) || inBrackets(md.slice(0, at) + before)) return whole;
    return `${before}([[${id}]])`;
  });
}
