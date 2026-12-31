// What the words beside a picture say of its colours. The four lights change the inks of every picture (design/lights.css),
// and a sentence such as "the dark points" has to stay true in each of them. So each picture carries what is said of it:
//   filled  open dots stand for the light ones, so at night they are filled with a light colour
//   shade   something is called black, white or pale: at night the picture lies on a moonlit sheet, with dark inks
//   green   something is called green, so its first colour stays a green in the evening too
// Where nothing is said, the inks turn freely.
const has = (words: string, w: string) =>
  new RegExp(`\\b(?:${w})\\b`, "i").test(words);
const HOLLOW =
  "filled|full|hollow|empty|open|ring|rings|ringed|circled|unfilled";
/** "light" as a colour, and not the light of a lamp. */
const LIGHT =
  "light(?:er)? (?:ones?|dots?|points?|squares?|parts?|boxes|box|lines?|cells?|green|entries|and dark)|dark and light|(?:the|a) light(?= )|light are";

/** What `caption` says of the figure `svg`. `around` is the whole text it stands in. */
export function saidOfFigure(
  svg: string,
  caption: string,
  around = "",
): string {
  const inks = new Set(
    [...svg.matchAll(/class="([^"]*)"/g)].flatMap((m) => m[1].split(/\s+/)),
  );
  const [dark, light] = [has(caption, "dark"), has(caption, LIGHT)];
  const out: string[] = [];
  if (
    has(
      caption,
      "black|white|pale|paler|darker|darkest|lighter|bright|brighter|blue|brown",
    ) ||
    (dark && !inks.has("a") && !inks.has("m")) ||
    (light && !inks.has("b") && !inks.has("c"))
  )
    out.push("shade");
  else if (
    inks.has("c") &&
    !has(caption, HOLLOW) &&
    (dark ||
      light ||
      (has(around, "dark (?:ones?|dots?|points?)") && !has(around, HOLLOW)))
  )
    out.push("filled");
  if (has(`${caption} ${around}`, "green")) out.push("green");
  return out.join(" ");
}

/** The figure with that mark on it. */
export function marked(svg: string, caption: string, around?: string): string {
  const said = saidOfFigure(svg, caption, around);
  return said ? svg.replace("<svg ", `<svg data-said="${said}" `) : svg;
}

/** What a thing to work with says of itself: the words in its own file, without its code. */
export function saidOfWords(words: string): string {
  const out: string[] = [];
  if (
    has(words, "dark|darker|black|white|pale|paler|bright|brighter|grey") ||
    has(words, LIGHT)
  )
    out.push("shade");
  if (has(words, "green")) out.push("green");
  return out.join(" ");
}

/** The words of a script that a reader may see: no comments, no names of classes, no imports. */
export const wordsOf = (code: string) =>
  code
    .replace(/\/\*[\s\S]*?\*\//g, "")
    .replace(/(^|\s)\/\/ .*$/gm, "$1")
    .replace(/^import .*$/gm, "")
    .replace(
      /[\w-]*(?:--|-)(?:dark|pale|green|white|black|light|bright|grey)\b/g,
      "",
    )
    .replace(
      /\b(?:dark|pale|green|white|black|light|bright|grey)\b(?=\s*(?:[=.,:;?)(\[\]]|&&|\|\|))(?![.,:] [A-Za-z])/g,
      "",
    );
