// A formula laid out once, for both apps: signs of the KaTeX fonts, lines and paths, each with its place in em.
// RaTeX does the layout, by the same rules as KaTeX on the site.
import { readFileSync } from "node:fs";
import * as ratex from "./node_modules/ratex-wasm/pkg/ratex_wasm.js";

ratex.initSync({ module: readFileSync(new URL("./node_modules/ratex-wasm/pkg/ratex_wasm_bg.wasm", import.meta.url)) });
const lay = (src, displayMode) => JSON.parse(ratex.renderLatex(src, null, displayMode));
const r3 = (v) => Math.round(v * 1000) / 1000;
const BREAKS = new Set(["bin", "rel"]);

/** The places where a line may end, as KaTeX has them: after a relation or an operation that stands in no brackets of TeX. */
function places(src, katex) {
  const depth = (s) => (s.match(/\\left(?![a-z])/g) ?? []).length - (s.match(/\\right(?![a-z])/g) ?? []).length;
  const nodes = katex.__parse(src, { displayMode: false, strict: "ignore" });
  return nodes.flatMap((n, i) => {
    const end = n.loc?.end;
    const breaks = n.type === "atom" && BREAKS.has(n.family) && i > 0 && i < nodes.length - 1;
    if (!breaks || end === undefined || depth(src.slice(0, end))) return [];
    try {
      const { width } = lay(`${src.slice(0, end)}{}`, false);
      return [{ x: width, ends: lay(src.slice(0, end), false).width }];
    } catch {
      return [];
    }
  });
}

function item(i, x0) {
  const x = r3(i.x - x0);
  switch (i.type) {
    case "GlyphPath":
      return { sign: String.fromCodePoint(i.char_code), font: i.font, x, y: r3(i.y), size: r3(i.scale) };
    case "Line":
      return { line: [x, r3(i.y), r3(i.width), r3(i.thickness)] };
    case "Rect":
      return { line: [x, r3(i.y + i.height / 2), r3(i.width), r3(i.height)] };
    case "Path":
      return { path: i.commands.flatMap((c) => ({ MoveTo: ["M", c.x, c.y], LineTo: ["L", c.x, c.y], CubicTo: ["C", c.x1, c.y1, c.x2, c.y2, c.x, c.y], QuadTo: ["Q", c.x1, c.y1, c.x, c.y], Close: ["Z"] })[c.type].map((v) => (typeof v === "number" ? r3(v) : v))), x, y: r3(i.y), filled: i.fill };
    default:
      throw new Error(`no place in the file for a ${i.type}`);
  }
}

export function layFormula({ src, displayMode }, katex) {
  const all = lay(src, displayMode);
  const cuts = displayMode ? [] : places(src, katex);
  const from = [0, ...cuts.map((c) => c.x)];
  const pieces = from.map((x, k) => ({ width: r3((cuts[k]?.x ?? all.width) - x), ...(cuts[k] ? { ends: r3(cuts[k].ends - x) } : {}), items: [] }));
  for (const i of all.items) {
    let k = from.length - 1;
    while (k > 0 && i.x < from[k] - 0.02) k--;
    pieces[k].items.push(item(i, from[k]));
  }
  return { height: r3(all.height), depth: r3(all.depth), pieces };
}
