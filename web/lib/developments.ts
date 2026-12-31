import path from "node:path";
import { existsSync, readFileSync } from "node:fs";
import { parse } from "yaml";
import { ROOT, fromPack, hasAtom, listDir, loadAtom, type LeanRecord } from "./repo";
import { atomBody, bodyUnderTitle, atomTitle, inline, md, plainText, shape, texText, escapeHtml } from "./render";
import type { CheckView } from "./check";
import { drillFigure, noteHtml, pileOf, teachHtml, type Figure } from "./drills";
import { isBrief, keyOf, type PileItem, type PileView } from "./drill";
import { formOf, shownBy, withCues, type Item } from "./form";
import { aloudHtml, benchOf, saidOfHand, worldsOf } from "./hands";
import { marked } from "./said";
import type { BenchView } from "./bench";
import type { World } from "../components/Worlds";
import { onSite } from "./subjectKeys";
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
  | { type: "live"; name: string; said: string; state: Record<string, unknown> }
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
const g = globalThis as typeof globalThis & { __archeDevs?: Map<string, Development> };

const PARTS = /^---\n([\s\S]*?)\n---\n([\s\S]*)$/;
/** All readings without their texts, which are most of their weight: what `npm run build` puts into the pack. */
export const packedReadings = () => [...developments().values()].map(({ source: _, ...d }) => d);
export const READINGS = "readings.json";

export function developments(): Map<string, Development> {
  if (g.__archeDevs) return g.__archeDevs;
  const out = new Map<string, Development>();
  const packed = fromPack<Omit<Development, "source">[]>(READINGS);
  if (packed) {
    // To read and go through eight hundred texts takes a server that has just started some seconds, and a page needs one or two.
    for (const d of packed) {
      let text: string | undefined;
      out.set(d.id, Object.defineProperty(d, "source", { enumerable: true, get: () => (text ??= PARTS.exec(readFileSync(path.join(ROOT, DIR, `${d.id}.md`), "utf8"))![2]) }) as Development);
    }
    return (g.__archeDevs = out);
  }
  for (const f of listDir(DIR)) {
    if (!f.startsWith("dev.") || !f.endsWith(".md") || !onSite(f)) continue;
    const text = readFileSync(path.join(ROOT, DIR, f), "utf8");
    const m = PARTS.exec(text);
    if (!m) continue;
    const meta = (parse(m[1]) ?? {}) as Partial<Development>;
    const id = meta.id ?? f.slice(0, -3);
    out.set(id, {
      id,
      title: meta.title ?? id,
      purpose: meta.purpose ?? "",
      status: meta.status ?? "draft",
      commission: meta.commission,
      assumes: (meta.assumes ?? []).filter((a) => a && typeof a.atom === "string"),
      shows: shownBy(formOf(m[2]).items).filter(hasAtom),
      source: m[2],
    });
  }
  return (g.__archeDevs = out);
}

/** The developments in which an atom is shown. */
export const shownIn = (atom: string) => [...developments().values()].filter((d) => d.shows.includes(atom));

const figure = (dev: string, name: string) => {
  const file = path.join(ROOT, DIR, dev, "figures", `${name}.svg`);
  return existsSync(file) ? readFileSync(file, "utf8").replace(/<\?xml[^>]*>\s*/, "") : null;
};

/** The figures of a reading, and those of the drills. */
export const figures = (devs: string[], around = ""): Figure => (name, caption = "") => {
  for (const d of devs) {
    const f = figure(d, name);
    if (f) return marked(f, caption, around);
  }
  return drillFigure(name, caption);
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

/** A renderer that sets each note beside the phrase it belongs to. */
function notesOf(notes: Map<string, string>, pic: Figure) {
  const aside = (name: string, after = "") => {
    const text = notes.get(name);
    return `<span class="aside${after}" role="note">${text === undefined ? `Missing note: ${escapeHtml(name)}` : noteHtml(text, pic)}</span>`;
  };
  return (text: string) => {
    const cues: { phrase: string; name: string }[] = [];
    const held = withCues(text, (phrase, name) => {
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
  const { items, notes } = formOf(dev.source);
  const pic = figures(dev.figuresOf ?? [dev.id], dev.source);
  const render = notesOf(notes, pic);
  const sections: Section[] = [];
  let n = 0;
  const missing = (what: string): Block[] => [{ type: "missing", what }];
  /** What the page shows for an item. */
  const blocksOf = (i: Item): Block[] => {
    switch (i.type) {
      case "prose":
        return [{ type: "prose", html: sectionsIn(render(i.text), sections) }];
      case "pause":
        return [{ type: "pause", html: render(i.text), answer: render(i.answer), ...(i.yes === undefined ? {} : { yes: i.yes }) }];
      case "note":
        return [{ type: "note", html: teachHtml(i.text, pic) }];
      case "aloud":
        return [{ type: "note", html: aloudHtml(i.text) }];
      case "said":
        return [{ type: "said", name: i.name, html: render(i.text) }];
      case "figure": {
        const svg = pic(i.name, i.text);
        return svg ? [{ type: "figure", svg, html: render(i.text) }] : missing(`the figure ${i.name}`);
      }
      case "recall":
        return [{ type: "recall", id: `${dev.id}/${i.name}`, html: render(i.text) }];
      case "claim":
        return [{ type: "claim", name: i.name, title: inline(i.title), html: render(i.text), proof: render(i.proof) }];
      case "write":
        return [{ type: "write", id: `${dev.id}/${i.name}`, name: i.name, size: i.size, title: inline(i.title), plain: plainText(i.title || dev.title), html: render(i.text), hints: i.hints.map(render), model: i.answers.map(render).join(""), signs: i.raw }];
      case "told": {
        const a = i.id ? loadAtom(i.id) : null;
        return a ? [{ type: "told", id: i.id, kind: a.kind, title: inline(i.title), html: render(shape(i.text)) }] : missing(i.id || "an atom without a name");
      }
      case "neighbours":
      case "techniques":
        return [{ type: i.type }];
      case "live":
        return [{ ...i, said: saidOfHand(i.name) }];
      case "bench": {
        const bench = benchOf(i.atom);
        return bench ? [{ type: "bench", bench, carry: i.carry }] : missing(`the bench of ${i.atom}`);
      }
      case "worlds": {
        const worlds = worldsOf(dev.id);
        return worlds ? [{ type: "worlds", worlds, proof: i.proof }] : missing("the other settings");
      }
      case "check": {
        const check = loadCheck(dev.id, i.name, ++n);
        return check ? [{ type: "check", check }] : missing(`the check ${i.name}`);
      }
      case "drills": {
        const pile = pileOf(dev.id, i.name, older);
        if (!pile) return missing(`the exercises ${i.name}`);
        return [...(pile.note ? [{ type: "note", html: teachHtml(pile.note, pic) } as const] : []), { type: "pile", pile }];
      }
      case "proofs": {
        const file = mapFile(dev.figuresOf ?? [dev.id], i.name);
        return file ? [{ type: "proofs", view: proofMap(parse(readFileSync(file, "utf8")) as ProofMapSpec, pic) }] : missing(`the map of proofs ${i.name}`);
      }
      case "atom":
      case "problem": {
        if (!onSite(i.id)) return [];
        const a = loadAtom(i.id);
        if (!a) return missing(i.id);
        const sol = i.type === "problem" ? loadAtom(`${i.id}.solution`) : null;
        return [{ type: i.type, id: i.id, kind: a.kind, html: bodyUnderTitle(i.id), solution: sol ? atomBody(sol.body) : undefined, lean: a.lean }];
      }
      case "unknown":
        return missing(`“${i.line}”`);
    }
  };
  return { blocks: items.flatMap(blocksOf), sections };
}

export interface RawCheck {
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

/** The file of an exercise of the older kind, `<reading>.<name>`. */
export function checkAsWritten(id: string): RawCheck | null {
  const at = id.lastIndexOf(".");
  // The id may come from anybody.
  if (!/^[\w-]+(\.[\w-]+)+$/.test(id) || !onSite(id)) return null;
  const file = path.join(ROOT, DIR, id.slice(0, at), "checks", `${id.slice(at + 1)}.yaml`);
  return existsSync(file) ? (parse(readFileSync(file, "utf8")) as RawCheck) : null;
}

/** An exercise of the older kind in a pile. A choice, a table and a number are set as drills are; the others keep their form. */
export function older(id: string): { item: PileItem; lean?: LeanRecord } | null {
  const [dev, name] = [id.slice(0, id.lastIndexOf(".")), id.slice(id.lastIndexOf(".") + 1)];
  const c = checkAsWritten(id);
  if (!c) return null;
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
