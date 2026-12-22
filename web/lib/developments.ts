import path from "node:path";
import { existsSync, readFileSync } from "node:fs";
import { parse } from "yaml";
import { ROOT, hasAtom, listDir, loadAtom, type LeanRecord } from "./repo";
import { atomBody, bodyUnderTitle, atomTitle, inline, md, shape, texText, escapeHtml } from "./render";
import type { CheckView } from "./check";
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
  | { type: "atom" | "problem"; id: string; kind: string; html: string; solution?: string; lean?: LeanRecord }
  /** An atom told in the words of the reading. Its link opens the atom itself. */
  | { type: "told"; id: string; kind: string; title: string; html: string }
  /** A question to stop at, with what there is to say about it folded away. */
  | { type: "pause"; html: string; answer: string }
  | { type: "proofs"; view: ProofMapView }
  | { type: "missing"; what: string }
  | { type: "check"; check: CheckView };

const DIR = "library/developments";
const DIRECTIVE = /^::(atom|problem|check|proofs)\s+(\S+)\s*$/;
/** `::live pairs group=z12 h=0 k=1`; a list is written `set=0,4,8`. */
const LIVE = /^::live\s+([\w-]+)((?:\s+[\w-]+=\S+)*)\s*$/;
const value = (v: string): unknown => (v.includes(",") ? v.split(",").map(value) : /^-?\d+$/.test(v) ? Number(v) : v);
/** `:::atom <id> | <title>` and `:::pause`, each closed by a line `:::`. */
const FENCE = /^:::(atom|pause)(?:\s+(\S+))?(?:\s*\|\s*(.+?))?\s*$/;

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

/** A renderer that sets each note beside the phrase it belongs to, and the source without the notes. */
function notesOf(dev: Development) {
  const notes = new Map<string, string>();
  const source = dev.source.replace(NOTE, (_, name: string, text: string) => {
    notes.set(name, text.replace(/^ {2}/gm, ""));
    return "";
  });
  // A note stands inside a paragraph, so it may hold no block of its own.
  const flat = (html: string) => html.replace(/<p>/g, '<span class="aside__p">').replace(/<\/p>/g, "</span>");
  const aside = (name: string) => {
    const text = notes.get(name);
    if (text === undefined) return `<span class="aside">Missing note: ${escapeHtml(name)}</span>`;
    const parts = text.split(/^!\[([\w-]+)\]\s*$/m);
    const html = parts.map((p, i) => (i % 2 ? `<span class="aside__fig">${figure(dev.id, p) ?? `Missing figure: ${escapeHtml(p)}`}</span>` : p.trim() ? flat(md(p)) : "")).join("");
    return `<span class="aside" role="note">${html}</span>`;
  };
  const render = (text: string) => {
    const cues: string[] = [];
    const held = text.replace(CUE, (_, phrase: string, name: string) => {
      cues.push(`<label class="cue" for="note-${name}">${inline(phrase)}</label><input class="cue__box" type="checkbox" id="note-${name}" aria-label="Show the note">${aside(name)}`);
      return `@@N${cues.length - 1}@@`;
    });
    // The stop after the phrase goes with it, or an unfolded note would leave it alone on the next line.
    return md(held).replace(/@@N(\d+)@@([.,:;?!]*)/g, (_, i: string, stop: string) =>
      stop ? cues[Number(i)].replace("</label><input", `<span class="cue__stop">${stop}</span></label><input`) : cues[Number(i)],
    );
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

export function readingOf(dev: Development): { blocks: Block[]; sections: Section[] } {
  const { source, render } = notesOf(dev);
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
        blocks.push({ type: "pause", html: render(ask), answer: render(reply) });
        continue;
      }
      const a = f[2] ? loadAtom(f[2]) : null;
      if (!a) blocks.push({ type: "missing", what: f[2] ?? "an atom without a name" });
      else blocks.push({ type: "told", id: f[2], kind: a.kind, title: inline(f[3] ?? ""), html: render(shape(text)) });
      continue;
    }
    const live = LIVE.exec(lines[i]);
    if (live) {
      flush();
      blocks.push({ type: "live", name: live[1], state: Object.fromEntries(live[2].trim().split(/\s+/).filter(Boolean).map((p) => [p.slice(0, p.indexOf("=")), value(p.slice(p.indexOf("=") + 1))])) });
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
    if (type === "proofs") {
      const file = path.join(ROOT, DIR, dev.id, "figures", `${name}.yaml`);
      blocks.push(existsSync(file) ? { type: "proofs", view: proofMap(parse(readFileSync(file, "utf8")) as ProofMapSpec, (f) => figure(dev.id, f)) } : { type: "missing", what: `the map of proofs ${name}` });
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
