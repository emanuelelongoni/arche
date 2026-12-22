import path from "node:path";
import { existsSync, readFileSync } from "node:fs";
import { parse } from "yaml";
import { ROOT, hasAtom, listDir, loadAtom, type LeanRecord } from "./repo";
import { atomBody, atomTitle, inline, md, shape, texText, escapeHtml } from "./render";
import type { CheckView } from "./check";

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
  | { type: "atom" | "problem"; id: string; kind: string; html: string; solution?: string; lean?: LeanRecord }
  | { type: "missing"; what: string }
  | { type: "check"; check: CheckView };

const DIR = "library/developments";
const DIRECTIVE = /^::(atom|problem|check)\s+(\S+)\s*$/;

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
      const d = DIRECTIVE.exec(l);
      return d && d[1] !== "check" ? [d[2]] : [];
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

export function blocksOf(dev: Development): Block[] {
  const onPage = new Set(dev.shows);
  const opts = { onPage };
  const blocks: Block[] = [];
  let prose: string[] = [];
  const flush = () => {
    if (prose.join("").trim()) blocks.push({ type: "prose", html: md(prose.join("\n"), opts) });
    prose = [];
  };
  let n = 0;
  for (const line of dev.source.split("\n")) {
    const d = DIRECTIVE.exec(line);
    if (!d) {
      prose.push(line);
      continue;
    }
    flush();
    const [, type, name] = d;
    if (type === "check") {
      const check = loadCheck(dev.id, name, ++n, opts);
      blocks.push(check ? { type: "check", check } : { type: "missing", what: `the check ${name}` });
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
      html: atomBody(a.body, opts),
      solution: sol ? atomBody(sol.body, opts) : undefined,
      lean: a.lean,
    });
  }
  flush();
  return blocks;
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

function loadCheck(dev: string, name: string, n: number, opts: { onPage: ReadonlySet<string> }): CheckView | null {
  const file = path.join(ROOT, DIR, dev, "checks", `${name}.yaml`);
  if (!existsSync(file)) return null;
  let c: RawCheck;
  try {
    c = parse(readFileSync(file, "utf8")) as RawCheck;
  } catch (e) {
    console.warn(`check ${dev} ${name} could not be read:`, (e as Error).message);
    return null;
  }
  const I = (s: string) => inline(String(s), opts);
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
    if (ch.multiple) form = `<p class="hint">Choose every one that applies.</p>${form}`;
    key = { form: "choice", answer: [ch.answer].flat() };
  } else if (c.blanks) {
    const b = c.blanks;
    form = `<div class="blanks">${md(b.text, opts).replace(/\{\{(\d+)\}\}/g, (whole, k: string) => {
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
      steps.map((s) => `<div class="step" data-step="${s.id}" role="button" tabindex="0" aria-pressed="false">${md(shape(s.md), opts)}</div>`).join("");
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
    question: md(c.question ?? "", opts),
    form: key ? form : `<p class="hint">This check has a form the reader does not know (${escapeHtml(c.form ?? "none")}).</p>`,
    key,
    explanation: md(c.explanation ?? "", opts),
    about: about
      ? `<a href="${opts.onPage.has(about) ? `#${about}` : `/atom/${about}`}">${inline(atomTitle(about)).replace(/<\/?a\b[^>]*>/g, "")}</a>${step ? `, ${/^s\d+$/.test(step) ? `step ${step.slice(1)}` : escapeHtml(step)}` : ""}`
      : "",
    lean: c.lean?.status === "certified" ? { declaration: c.lean.declaration ?? "", scope: c.lean.scope ?? "" } : null,
  };
}
