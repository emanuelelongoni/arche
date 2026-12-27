import path from "node:path";
import { existsSync, readFileSync } from "node:fs";
import { parse } from "yaml";
import { ROOT, hasAtom, listDir, loadAtom, type LeanRecord } from "./repo";
import { atomBody, bodyUnderTitle, atomTitle, inline, md, plainText, shape, texText, escapeHtml } from "./render";
import type { CheckView } from "./check";
import { drillFigure, noteHtml, pileOf, teachHtml } from "./drills";
import { isBrief, keyOf, type PileItem, type PileView } from "./drill";
import { aloudHtml, benchOf, worldsOf } from "./hands";
import type { BenchView } from "./bench";
import type { World } from "../components/Worlds";
import { proofMap, type ProofMapSpec, type ProofMapView } from "./proofmap";

export interface Development {
  id: string;
  title: string;
  purpose: string;
  status: string;
  commission?: string;
  assumes: { atom: string; capability?: string }[];
  /** Atoms and problems shown, in reading order. */
  shows: string[];
  source: string;
}

export type Block =
  | { type: "prose"; html: string }
  /** Something that computes: one of components/study/objects.tsx, and how it is set at first. */
  | { type: "live"; name: string; state: Record<string, unknown> }
  /** Sentences whose numbers can be changed: the text says them as they are at first. */
  | { type: "said"; name: string; html: string }
  /** A picture as wide as the text and its margin, with words below it. */
  | { type: "figure"; svg: string; html: string }
  /** A proof with its conditions, one of which the reader takes away. `carry`: it can also speak of the step that the reader drew. */
  | { type: "bench"; bench: BenchView; carry: boolean }
  /** One statement, or its proof, in several settings. */
  | { type: "worlds"; worlds: World[]; proof: boolean }
  | { type: "atom" | "problem"; id: string; kind: string; html: string; solution?: string; lean?: LeanRecord }
  /** An atom told in the words of the reading. Its link opens the atom itself. */
  | { type: "told"; id: string; kind: string; title: string; html: string }
  /** A question to stop at, with what there is to say about it folded away. */
  | { type: "pause"; html: string; answer: string; /** Where the question is one of yes or no: the right answer. */ yes?: boolean }
  /** A note in the margin that hangs on no phrase. */
  | { type: "note"; html: string }
  /** Drills, one behind the other. Their note is a block before them. */
  | { type: "pile"; pile: PileView }
  /** A question to answer in writing, with hints and one good answer. */
  | { type: "write"; id: string; name: string; size: "line" | "short" | "proof"; title: string; plain: string; html: string; hints: string[]; model: string; signs: string }
  /** A statement that no atom holds, with its proof folded away. `name` is its entry in the page's mathematics. */
  | { type: "claim"; name: string; title: string; html: string; proof: string }
  /** The neighbours of the page's atom, or the techniques at work in it: only on the page of an atom (lib/pages.ts). */
  | { type: "neighbours" | "techniques" }
  /** What was written under `id`, shown again. */
  | { type: "recall"; id: string; html: string }
  | { type: "proofs"; view: ProofMapView }
  | { type: "missing"; what: string }
  | { type: "check"; check: CheckView };

const DIR = "library/developments";
const DIRECTIVE = /^::(atom|problem|check|proofs|drills)\s+(\S+)\s*$/;
/** `::live pairs group=z12 h=0 k=1`; a list is written `set=0,4,8`. */
const LIVE = /^::live\s+([\w-]+(?:\/[\w-]+)?)((?:\s+[\w-]+=\S+)*)\s*$/;
const value = (v: string): unknown => (v.includes(",") ? v.split(",").map(value) : /^-?\d+$/.test(v) ? Number(v) : v);
/** `::bench <atom>`, with `carry` where the reader has drawn a step; `::worlds statement` and `::worlds proof`. */
const BENCH = /^::bench\s+(\S+)(\s+carry)?\s*$/;
const WORLDS = /^::worlds\s+(statement|proof)\s*$/;
const PLACE = /^::(neighbours|techniques)\s*$/;
/** `:::live <name>`, `:::figure <name>`, `:::aloud`, `:::atom <id> | <title>`, `:::claim <name> | <title>`, `:::pause`, `:::pause yes`, `:::note`, `:::write <name> <size> | <title>` and `:::recall <name>`, each closed by a line `:::`. */
const FENCE = /^:::(atom|pause|note|write|recall|claim|live|figure|aloud)(?:\s+([^\s|]+))?(?:\s+(line|short|proof))?(?:\s*\|\s*(.+?))?\s*$/;

const g = globalThis as typeof globalThis & { __archeDevs?: Map<string, Development> };

export function developments(): Map<string, Development> {
  if (g.__archeDevs) return g.__archeDevs;
  const out = new Map<string, Development>();
  for (const f of listDir(DIR)) {
    if (!f.startsWith("dev.") || !f.endsWith(".md")) continue;
    const text = readFileSync(path.join(ROOT, DIR, f), "utf8");
    const m = /^---\n([\s\S]*?)\n---\n([\s\S]*)$/.exec(text);
    if (!m) continue;
    const meta = (parse(m[1]) ?? {}) as Partial<Development>;
    const id = meta.id ?? f.slice(0, -3);
    const shows = m[2].split("\n").flatMap((l) => {
      const d = DIRECTIVE.exec(l) ?? FENCE.exec(l);
      return d?.[2] && (d[1] === "atom" || d[1] === "problem") ? [d[2]] : [];
    });
    out.set(id, {
      id,
      title: meta.title ?? id,
      purpose: meta.purpose ?? "",
      status: meta.status ?? "draft",
      commission: meta.commission,
      assumes: (meta.assumes ?? []).filter((a) => a && typeof a.atom === "string"),
      shows: [...new Set(shows)].filter(hasAtom),
      source: m[2],
    });
  }
  return (g.__archeDevs = out);
}

/** The developments in which an atom is shown. */
export const shownIn = (atom: string) => [...developments().values()].filter((d) => d.shows.includes(atom));

/** Notes for the margin: `[a phrase][^name]` in the text, `[^name]: the note` anywhere in the source. */
const NOTE = /^\[\^([\w-]+)\]:\s*([\s\S]*?)(?=\n\s*\n(?! {2})|(?![\s\S]))/gm;
const CUE = /\[((?:\$[^$]*\$|[^\]$[])+)\]\[\^([\w-]+)\]/g;

const figure = (dev: string, name: string) => {
  const file = path.join(ROOT, DIR, dev, "figures", `${name}.svg`);
  return existsSync(file) ? readFileSync(file, "utf8").replace(/<\?xml[^>]*>\s*/, "") : null;
};

/** The figures of a reading, and those of the drills. */
export const figures = (devs: string[]) => (name: string) => {
  for (const d of devs) {
    const f = figure(d, name);
    if (f) return f;
  }
  return drillFigure(name);
};

/** The file of a map of proofs: a page has its own, and may show one of a reading that leads to it. */
const mapFile = (devs: string[], name: string) =>
  [...devs.map((d) => path.join(ROOT, DIR, d, "figures", `${name}.yaml`)), path.join(ROOT, "library", "pages", "figures", `${name}.yaml`)].find(existsSync);

/** What is written in the form of a reading: a reading, or the page of an atom. */
export interface Written {
  id: string;
  title: string;
  source: string;
  /** The readings whose figures it may use, if that is not itself. */
  figuresOf?: string[];
}

/** A renderer that sets each note beside the phrase it belongs to, and the source without the notes. */
function notesOf(dev: Written) {
  const notes = new Map<string, string>();
  const pic = figures(dev.figuresOf ?? [dev.id]);
  const source = dev.source.replace(NOTE, (_, name: string, text: string) => {
    notes.set(name, text.replace(/^ {2}/gm, ""));
    return "";
  });
  const aside = (name: string, after = "") => {
    const text = notes.get(name);
    return `<span class="aside${after}" role="note">${text === undefined ? `Missing note: ${escapeHtml(name)}` : noteHtml(text, pic)}</span>`;
  };
  const render = (text: string) => {
    const cues: { phrase: string; name: string }[] = [];
    const held = text.replace(CUE, (_, phrase: string, name: string) => {
      cues.push({ phrase, name });
      return `@@N${cues.length - 1}@@`;
    });
    // In the margin a note starts beside its phrase. Where there is no margin it follows the paragraph
    // or the list, and does not cut the sentence in two. So it is written twice, and the style shows one.
    return md(held)
      .replace(/<(p|ul|ol)\b[\s\S]*?<\/\1>/g, (block) => block + [...block.matchAll(/@@N(\d+)@@/g)].map((m) => aside(cues[Number(m[1])].name, " aside--after")).join(""))
      // The stop after the phrase goes with it, so that it cannot begin the next line.
      .replace(/@@N(\d+)@@([.,:;?!]*)/g, (_, i: string, stop: string) => {
        const { phrase, name } = cues[Number(i)];
        return `<span class="cue">${inline(phrase)}${stop && `<span class="cue__stop">${stop}</span>`}</span>${aside(name)}`;
      });
  };
  return { source, render };
}

export interface Section {
  id: string;
  html: string;
}

/** Gives each section heading an anchor, and lists them for the way through the page. */
function sectionsIn(html: string, sections: Section[]): string {
  return html.replace(/<h2>([\s\S]*?)<\/h2>/g, (_, t: string) => {
    const id = `part-${sections.length + 1}`;
    sections.push({ id, html: t });
    return `<h2 id="${id}">${t}</h2>`;
  });
}

export function readingOf(dev: Written): { blocks: Block[]; sections: Section[] } {
  const { source, render } = notesOf(dev);
  const pic = figures(dev.figuresOf ?? [dev.id]);
  const blocks: Block[] = [];
  const sections: Section[] = [];
  let prose: string[] = [];
  const flush = () => {
    if (prose.join("").trim()) blocks.push({ type: "prose", html: sectionsIn(render(prose.join("\n")), sections) });
    prose = [];
  };
  let n = 0;
  const lines = source.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const f = FENCE.exec(lines[i]);
    if (f) {
      flush();
      const body: string[] = [];
      while (++i < lines.length && lines[i].trim() !== ":::") body.push(lines[i]);
      const text = body.join("\n");
      if (f[1] === "pause") {
        const [ask, reply = ""] = text.split(/^\+\+\+$/m);
        blocks.push({ type: "pause", html: render(ask), answer: render(reply), ...(f[2] === "yes" || f[2] === "no" ? { yes: f[2] === "yes" } : {}) });
        continue;
      }
      if (f[1] === "note") {
        blocks.push({ type: "note", html: teachHtml(text, pic) });
        continue;
      }
      if (f[1] === "live") {
        blocks.push({ type: "said", name: f[2] ?? "", html: render(text) });
        continue;
      }
      if (f[1] === "figure") {
        const svg = pic(f[2] ?? "");
        blocks.push(svg ? { type: "figure", svg, html: render(text) } : { type: "missing", what: `the figure ${f[2]}` });
        continue;
      }
      if (f[1] === "aloud") {
        blocks.push({ type: "note", html: aloudHtml(text) });
        continue;
      }
      if (f[1] === "recall") {
        blocks.push({ type: "recall", id: `${dev.id}/${f[2]}`, html: render(text) });
        continue;
      }
      if (f[1] === "claim") {
        const [says, proof = ""] = text.split(/^\+\+\+$/m);
        blocks.push({ type: "claim", name: f[2] ?? "", title: inline(f[4] ?? ""), html: render(says), proof: render(proof) });
        continue;
      }
      if (f[1] === "write") {
        // The question, then hints after `+++ hint`, then one good answer after `+++`.
        const [ask, ...rest] = text.split(/^(?=\+\+\+)/m);
        const hints = rest.filter((t) => /^\+\+\+ hint/.test(t)).map((t) => render(t.replace(/^\+\+\+ hint/, "")));
        const model = rest.filter((t) => !/^\+\+\+ hint/.test(t)).map((t) => render(t.replace(/^\+\+\+/, ""))).join("");
        blocks.push({ type: "write", id: `${dev.id}/${f[2]}`, name: f[2], size: (f[3] as "line" | undefined) ?? "proof", title: inline(f[4] ?? ""), plain: plainText(f[4] ?? dev.title), html: render(ask), hints, model, signs: text });
        continue;
      }
      const a = f[2] ? loadAtom(f[2]) : null;
      if (!a) blocks.push({ type: "missing", what: f[2] ?? "an atom without a name" });
      else blocks.push({ type: "told", id: f[2], kind: a.kind, title: inline(f[4] ?? ""), html: render(shape(text)) });
      continue;
    }
    const place = PLACE.exec(lines[i]);
    if (place) {
      flush();
      blocks.push({ type: place[1] as "neighbours" | "techniques" });
      continue;
    }
    const live = LIVE.exec(lines[i]);
    if (live) {
      flush();
      blocks.push({ type: "live", name: live[1], state: Object.fromEntries(live[2].trim().split(/\s+/).filter(Boolean).map((p) => [p.slice(0, p.indexOf("=")), value(p.slice(p.indexOf("=") + 1))])) });
      continue;
    }
    const onBench = BENCH.exec(lines[i]);
    if (onBench) {
      flush();
      const bench = benchOf(onBench[1]);
      blocks.push(bench ? { type: "bench", bench, carry: !!onBench[2] } : { type: "missing", what: `the bench of ${onBench[1]}` });
      continue;
    }
    const said = WORLDS.exec(lines[i]);
    if (said) {
      flush();
      const worlds = worldsOf(dev.id);
      blocks.push(worlds ? { type: "worlds", worlds, proof: said[1] === "proof" } : { type: "missing", what: "the other settings" });
      continue;
    }
    const d = DIRECTIVE.exec(lines[i]);
    if (!d) {
      prose.push(lines[i]);
      continue;
    }
    flush();
    const [, type, name] = d;
    if (type === "check") {
      const check = loadCheck(dev.id, name, ++n);
      blocks.push(check ? { type: "check", check } : { type: "missing", what: `the check ${name}` });
      continue;
    }
    if (type === "drills") {
      const pile = pileOf(dev.id, name, older);
      if (!pile) blocks.push({ type: "missing", what: `the exercises ${name}` });
      else {
        if (pile.note) blocks.push({ type: "note", html: teachHtml(pile.note, pic) });
        blocks.push({ type: "pile", pile });
      }
      continue;
    }
    if (type === "proofs") {
      const file = mapFile(dev.figuresOf ?? [dev.id], name);
      blocks.push(file ? { type: "proofs", view: proofMap(parse(readFileSync(file, "utf8")) as ProofMapSpec, pic) } : { type: "missing", what: `the map of proofs ${name}` });
      continue;
    }
    const a = loadAtom(name);
    if (!a) {
      blocks.push({ type: "missing", what: name });
      continue;
    }
    const sol = type === "problem" ? loadAtom(`${name}.solution`) : null;
    blocks.push({
      type: type as "atom" | "problem",
      id: name,
      kind: a.kind,
      html: bodyUnderTitle(name),
      solution: sol ? atomBody(sol.body) : undefined,
      lean: a.lean,
    });
  }
  flush();
  return { blocks, sections };
}

interface RawCheck {
  id?: string;
  form?: string;
  about?: { atom?: string; step?: string };
  question?: string;
  explanation?: string;
  lean?: LeanRecord;
  number?: { answer: number };
  table?: { columns: string[]; rows: { label: string; answers: number[] }[] };
  expression?: { accept: string[]; keyboard?: string[]; placeholder?: string };
  choice?: { options: string[]; answer: number | number[]; multiple?: boolean };
  blanks?: { text: string; items: { options: string[]; answer: number }[] };
  match?: { left: string[]; right: string[]; answer: number[] };
  locate?: { proof: string; answer: string[] };
  order?: { items: string[]; answer: number[] };
}

/** An exercise of the older kind in a pile. A choice, a table and a number are set as drills are; the others keep their form. */
export function older(id: string): { item: PileItem; lean?: LeanRecord } | null {
  const [dev, name] = [id.slice(0, id.lastIndexOf(".")), id.slice(id.lastIndexOf(".") + 1)];
  const file = path.join(ROOT, DIR, dev, "checks", `${name}.yaml`);
  if (!existsSync(file)) return null;
  const c = parse(readFileSync(file, "utf8")) as RawCheck;
  const said = { id, question: md(c.question ?? ""), explanation: md(c.explanation ?? "") };
  if (c.choice) {
    const options = c.choice.options.map(String);
    return { item: { type: "drill", drill: { ...said, form: "choice", options: options.map((o) => inline(o)), many: c.choice.multiple, brief: isBrief(options), answer: keyOf(c.choice.answer) } }, lean: c.lean };
  }
  if (c.table) {
    const { columns, rows } = c.table;
    const fields = rows.flatMap((r) => r.answers.map((_, j) => ({ label: inline(columns[j]), head: j ? undefined : inline(r.label) })));
    return { item: { type: "drill", drill: { ...said, form: "numbers", rows: fields, answer: rows.flatMap((r) => r.answers) } }, lean: c.lean };
  }
  if (c.number) return { item: { type: "drill", drill: { ...said, form: "numbers", rows: [{ label: "Your answer" }], answer: [c.number.answer] } }, lean: c.lean };
  // Each has a number of its own, by which the buttons of one question belong together.
  const check = loadCheck(dev, name, 1000 + (piled += 1));
  return check && { item: { type: "check", check }, lean: c.lean };
}
let piled = 0;

const KEY: Record<string, string> = { "^{-1}": "⁻¹", "\\cap": "∩", "'": "′" };

/** A menu option as text. Two-digit cycles such as (12) are spaced as the tool spaces them. */
const optionText = (s: string) =>
  escapeHtml(
    texText(String(s)).replace(/\((\d)(\d)(\d?)\)/g, (_, a: string, b: string, c: string) => `(${[a, b, c].filter(Boolean).join(" ")})`),
  );

const select = (k: number | string, first: string, options: string[], name: string) =>
  `<select data-k="${k}" aria-label="${name}"><option value="">${first}</option>${options.map((o, i) => `<option value="${i}">${o}</option>`).join("")}</select>`;

/** The steps of a proof: its body cut at the headings "*Step n.". */
export function stepsOf(body: string): { id: string; md: string }[] {
  return body.split(/^(?=\*Step \d+\.)/m).flatMap((p) => {
    const m = /^\*Step (\d+)\./.exec(p);
    return m ? [{ id: `s${m[1]}`, md: p.trim() }] : [];
  });
}

function loadCheck(dev: string, name: string, n: number): CheckView | null {
  const file = path.join(ROOT, DIR, dev, "checks", `${name}.yaml`);
  if (!existsSync(file)) return null;
  let c: RawCheck;
  try {
    c = parse(readFileSync(file, "utf8")) as RawCheck;
  } catch (e) {
    console.warn(`check ${dev} ${name} could not be read:`, (e as Error).message);
    return null;
  }
  const I = (s: string) => inline(String(s));
  let form = "";
  let key: CheckView["key"] | null = null;
  if (c.number) {
    form = `<label class="numeric">Answer <input type="number" step="any" data-k="0" inputmode="decimal"></label>`;
    key = { form: "number", answer: c.number.answer };
  } else if (c.table) {
    const t = c.table;
    const cell = (i: number, j: number) => `<td><input type="number" step="1" data-k="${i}.${j}" inputmode="numeric" aria-label="row ${i + 1}, column ${j + 1}"></td>`;
    form =
      `<div class="md-body__table-wrap"><table><thead><tr><th></th>${t.columns.map((h) => `<th scope="col">${I(h)}</th>`).join("")}</tr></thead><tbody>` +
      t.rows.map((r, i) => `<tr><th scope="row">${I(r.label)}</th>${r.answers.map((_, j) => cell(i, j)).join("")}</tr>`).join("") +
      `</tbody></table></div>`;
    key = { form: "table", answer: t.rows.map((r) => r.answers) };
  } else if (c.expression) {
    const e = c.expression;
    form =
      `<input class="input expr" type="text" data-k="0" placeholder="${escapeHtml(e.placeholder ?? "")}" autocomplete="off" autocapitalize="off" spellcheck="false" aria-label="Your expression">` +
      `<div class="keys">${(e.keyboard ?? []).map((k) => `<button type="button" class="btn" data-key="${escapeHtml(KEY[k] ?? k)}">${escapeHtml(KEY[k] ?? k)}</button>`).join("")}</div><div class="preview" aria-hidden="true"></div>`;
    key = { form: "expression", accept: e.accept };
  } else if (c.choice) {
    const ch = c.choice;
    form = ch.options
      .map((o, i) => `<label class="opt"><input type="${ch.multiple ? "checkbox" : "radio"}" name="c${n}" value="${i}"><span>${I(o)}</span></label>`)
      .join("");
    if (ch.multiple && !/select all|choose (all|every)/i.test(c.question ?? "")) form = `<p class="hint">Choose every one that applies.</p>${form}`;
    key = { form: "choice", answer: [ch.answer].flat() };
  } else if (c.blanks) {
    const b = c.blanks;
    form = `<div class="blanks">${md(b.text).replace(/\{\{(\d+)\}\}/g, (whole, k: string) => {
      const it = b.items[Number(k) - 1];
      return it ? select(Number(k) - 1, "choose", it.options.map(optionText), `blank ${k}`) : whole;
    })}</div>`;
    key = { form: "blanks", answer: b.items.map((i) => i.answer) };
  } else if (c.match) {
    const m = c.match;
    form = `<table class="match"><tbody>${m.left
      .map((l, i) => `<tr><th scope="row">${I(l)}</th><td aria-hidden="true">↦</td><td>${select(i, "choose", m.right.map(optionText), `match for item ${i + 1}`)}</td></tr>`)
      .join("")}</tbody></table>`;
    key = { form: "match", answer: m.answer };
  } else if (c.locate) {
    const steps = stepsOf(loadAtom(c.locate.proof)?.body ?? "");
    form =
      `<p class="hint">Choose the step, or steps.</p>` +
      steps.map((s) => `<div class="step" data-step="${s.id}" role="button" tabindex="0" aria-pressed="false">${md(shape(s.md))}</div>`).join("");
    key = { form: "locate", answer: c.locate.answer };
  } else if (c.order) {
    const o = c.order;
    form = `<ol class="order">${o.items.map((x, i) => `<li>${select(i, "place", o.items.map((_, j) => String(j + 1)), `place of item ${i + 1}`)}<span>${I(x)}</span></li>`).join("")}</ol>`;
    key = { form: "order", answer: o.answer };
  }
  const step = c.about?.step;
  const about = c.about?.atom;
  return {
    id: c.id ?? `${dev}.${name}`,
    n,
    question: md(c.question ?? ""),
    form: key ? form : `<p class="hint">This check has a form the reader does not know (${escapeHtml(c.form ?? "none")}).</p>`,
    key,
    explanation: md(c.explanation ?? ""),
    about: about
      ? `<a href="/atom/${about}">${inline(atomTitle(about)).replace(/<\/?a\b[^>]*>/g, "")}</a>${step ? `, ${/^s\d+$/.test(step) ? `step ${step.slice(1)}` : escapeHtml(step)}` : ""}`
      : "",
    lean: c.lean?.status === "certified" ? { declaration: c.lean.declaration ?? "", scope: c.lean.scope ?? "" } : null,
  };
}
