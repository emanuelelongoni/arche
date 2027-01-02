// Makes the file that both apps read from one reading of the site:
//   node pack.mjs <checkout>/web <id of the reading> <file to write>
// The reading goes through the site's own code (lib/developments.ts), so that the apps and the site
// cannot understand a text differently. Its HTML is then taken apart into paragraphs, runs of words,
// formulas and figures, and nothing of HTML is left. README.md describes the file.
import { writeFileSync } from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { layFormula } from "./formula.mjs";
import { figureOf } from "./figure.mjs";
import { parseHtml } from "./html.mjs";

const [web, id, out] = process.argv.slice(2);
if (!out) throw new Error("node pack.mjs <checkout>/web <id of the reading> <file to write>");
const at = (p) => pathToFileURL(path.resolve(web, p)).href;
process.env.ARCHE_ROOT ??= path.resolve(web, "..");
process.chdir(web);

await import(at("scripts/hooks.mjs"));
const { default: katex } = await import(at("node_modules/katex/dist/katex.mjs"));

// ── Formulas ──────────────────────────────────────────────────────────────────────────────────
// Where the site would set a formula, only its number is left in the text.
const sources = [];
const numbers = new Map();
katex.renderToString = (src, { displayMode = false } = {}) => {
  const key = `${displayMode}${src}`;
  if (!numbers.has(key)) numbers.set(key, sources.push({ src, displayMode }) - 1);
  return `<tex n="${numbers.get(key)}"></tex>`;
};

const { developments, readingOf } = await import(at("lib/developments.ts"));
const { inline, isUntitled, texText, titleHtml } = await import(at("lib/render.ts"));
const { kindName } = await import(at("lib/repo.ts"));

// ── From HTML to runs and blocks ──────────────────────────────────────────────────────────────
const INLINE = new Set(["#text", "tex", "em", "strong", "a", "code", "span", "br", "b", "i", "small", "sup", "sub"]);
const has = (n, c) => (n.attrs?.class ?? "").split(" ").includes(c);
const isAside = (n) => has(n, "aside");

/** Words, each with how they are set. Neighbours that are set alike are joined. */
function runs(nodes, style = {}) {
  const list = [];
  for (const n of nodes) {
    if (n.name === "#text") list.push({ text: n.text.replace(/\s+/g, " "), ...style });
    else if (n.name === "tex") list.push({ formula: Number(n.attrs.n), ...style });
    else if (n.name === "br") list.push({ text: "\n", ...style });
    else if (n.name === "svg" || isAside(n)) continue;
    else {
      const more = { ...style };
      if (n.name === "em" || n.name === "i") more.italic = !style.italic;
      if (n.name === "strong" || n.name === "b") more.bold = true;
      if (n.name === "code") more.code = true;
      if (n.name === "small") more.small = true;
      if (n.name === "a") more.link = n.attrs.href;
      if (has(n, "cue")) more.cue = true;
      if (has(n, "runin") || has(n, "to-come")) more.italic = true;
      if (has(n, "aside__lead")) more.lead = true;
      list.push(...runs(n.children, more));
    }
  }
  const joined = [];
  for (const r of list) {
    const last = joined.at(-1);
    const { text, ...how } = r;
    if (text !== undefined && last?.text !== undefined && JSON.stringify(how) === JSON.stringify((({ text: _, ...h }) => h)(last))) last.text += text;
    else if (text !== "") joined.push({ ...r });
  }
  return joined;
}
const trim = (list) => {
  if (list[0]?.text) list[0].text = list[0].text.trimStart();
  if (list.at(-1)?.text) list.at(-1).text = list.at(-1).text.trimEnd();
  return list.filter((r) => r.text !== "");
};

function blocks(nodes) {
  const list = [];
  let loose = [];
  const close = () => {
    const r = trim(runs(loose));
    loose = [];
    // A formula alone in its paragraph stands in the middle of a line of its own.
    if (r.length === 1 && r[0].formula !== undefined && sources[r[0].formula].displayMode) list.push({ type: "formula", formula: r[0].formula });
    else if (r.length) list.push({ type: "text", runs: r });
  };
  for (const n of nodes) {
    // Each note stands twice in the site's HTML, beside its phrase and after the paragraph. The second one is taken.
    if (isAside(n)) {
      if (has(n, "aside--after") || has(n, "aside--teach")) (close(), list.push({ type: "note", blocks: blocks(n.children) }));
      continue;
    }
    if (n.name === "tex" && sources[Number(n.attrs.n)].displayMode) {
      close();
      list.push({ type: "formula", formula: Number(n.attrs.n) });
      continue;
    }
    if (n.name === "svg") {
      close();
      list.push(figureOf(n));
      continue;
    }
    if (INLINE.has(n.name) && !["aside__p", "aside__fig"].some((c) => has(n, c))) {
      loose.push(n);
      continue;
    }
    close();
    if (has(n, "parthead")) list.push({ type: "heading", level: 4, runs: trim(runs(n.children)) });
    else if (n.name === "p" || n.name === "div" || n.name === "span") list.push(...blocks(n.children));
    else if (/^h[2-4]$/.test(n.name)) list.push({ type: "heading", level: Number(n.name[1]), ...(n.attrs.id ? { id: n.attrs.id } : {}), runs: trim(runs(n.children)) });
    else if (n.name === "ul" || n.name === "ol") list.push({ type: "list", numbered: n.name === "ol", items: n.children.filter((c) => c.name === "li").map((c) => blocks(c.children)) });
    else if (n.name === "blockquote") list.push({ type: "quote", blocks: blocks(n.children) });
    else throw new Error(`no place in the file for <${n.name}>`);
  }
  close();
  return list;
}
const setBlocks = (html) => blocks(parseHtml(html));
const setRuns = (html) => trim(runs(parseHtml(html)));

// ── The reading ───────────────────────────────────────────────────────────────────────────────
const dev = developments().get(id);
if (!dev) throw new Error(`no reading ${id}`);
const { blocks: made, sections } = readingOf(dev);

function block(b) {
  switch (b.type) {
    case "prose":
      return setBlocks(b.html);
    case "told":
      return { type: "statement", id: b.id, kind: kindName(b.kind), false: b.kind === "refuted-claim", title: setRuns(b.title), blocks: setBlocks(b.html) };
    case "problem":
      return { type: "problem", id: b.id, title: isUntitled(b.id) ? [] : setRuns(titleHtml(b.id)), blocks: setBlocks(b.html), solution: b.solution ? setBlocks(b.solution) : [] };
    case "pause":
      return { type: "pause", ask: setBlocks(b.html), answer: setBlocks(b.answer) };
    case "note":
      return setBlocks(b.html);
    case "recall":
      return { type: "recall", id: b.id, blocks: setBlocks(b.html) };
    case "write":
      return { type: "write", id: b.id, size: b.size, title: setRuns(b.title), ask: setBlocks(b.html), hints: b.hints.map(setBlocks), answer: setBlocks(b.model) };
    case "live":
      return { type: "drawing", name: b.name, state: b.state };
    case "proofs":
      return {
        type: "proofs",
        says: b.view.alt,
        caption: setRuns(b.view.caption),
        sizes: b.view.sizes.map((s) => ({
          width: s.width,
          height: s.height,
          ground: s.ground,
          ...figureOf(parseHtml(`<svg viewBox="0 0 ${s.width} ${s.height}"><path class="body" d="${s.body}"/>${s.lines.map((d) => `<path class="line" d="${d}"/>`).join("")}</svg>`)[0]),
          rooms: s.rooms.map((r) => ({ x: r.left, y: r.top, width: r.width, tone: r.tone, runs: setRuns(r.html) })),
        })),
      };
    case "pile":
      return {
        type: "drills",
        id: b.pile.id,
        title: setRuns(b.pile.title),
        show: b.pile.show,
        items: b.pile.items.map((i) => {
          if (i.type !== "drill") throw new Error(`no place in the file for a ${i.type} in ${b.pile.id}`);
          const d = i.drill;
          return {
            id: d.id,
            form: d.form,
            many: !!d.many,
            brief: !!d.brief,
            question: setBlocks(d.question),
            options: (d.options ?? []).map(setRuns),
            notes: (d.notes ?? []).map(setRuns),
            rows: (d.rows ?? []).map((r) => setRuns(r.label)),
            answer: d.answer,
            explanation: setBlocks(d.explanation),
          };
        }),
      };
    default:
      throw new Error(`no place in the file for ${b.type}: ${JSON.stringify(b).slice(0, 200)}`);
  }
}
const pack = {
  format: 1,
  id,
  title: setRuns(inline(dev.title)),
  sections: sections.map((s) => ({ id: s.id, runs: setRuns(s.html) })),
  blocks: made.flatMap(block),
};
pack.formulas = sources.map((s) => ({ ...layFormula(s, katex), says: texText(s.src).replace(/\s+/g, " ").trim() }));
writeFileSync(path.resolve(process.env.INIT_CWD ?? "/", out), JSON.stringify(pack));
console.log(`${id}: ${pack.blocks.length} blocks, ${pack.formulas.length} formulas, ${(JSON.stringify(pack).length / 1024).toFixed(0)} KB`);
