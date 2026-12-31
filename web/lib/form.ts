// The form in which readings, the pages of atoms and guides are written, read once for everybody: the page
// (lib/developments.ts), an assistant (lib/mcp/tell.ts), the reviewer (lib/review/exercise.ts) and the search.
// Nothing here is HTML, and nothing is looked up: an item holds what the writer wrote, in Markdown.
// The marks are explained in library/developments/README.md. tools/form.py knows them too, for the checks before
// a merge, and tests/fixtures/form/examples.json holds examples that both must read alike.

export type Size = "line" | "short" | "proof";
export type Item =
  | { type: "prose"; text: string }
  /** An atom or problem as the library has it. */
  | { type: "atom" | "problem"; id: string }
  /** An atom in the words of the page. */
  | { type: "told"; id: string; title: string; text: string }
  /** `yes`: for a question of yes or no, the right answer. */
  | { type: "pause"; text: string; answer: string; yes?: boolean }
  | { type: "note"; text: string }
  /** How signs are said out loud. */
  | { type: "aloud"; text: string }
  /** `raw` is all that stands in the box. */
  | { type: "write"; name: string; size: Size; title: string; text: string; hints: string[]; answers: string[]; raw: string }
  /** What the reader wrote under `name`, shown again. */
  | { type: "recall"; name: string; text: string }
  /** A statement that no atom holds. */
  | { type: "claim"; name: string; title: string; text: string; proof: string }
  | { type: "live"; name: string; state: Record<string, unknown> }
  /** Sentences whose numbers can be changed. */
  | { type: "said"; name: string; text: string }
  | { type: "figure"; name: string; text: string }
  | { type: "bench"; atom: string; carry: boolean }
  | { type: "worlds"; proof: boolean }
  | { type: "neighbours" | "techniques" }
  | { type: "check" | "drills" | "proofs"; name: string }
  /** A line that looks like a mark and is none. */
  | { type: "unknown"; line: string };

export interface Fault {
  /** Counted from 1, in the source that was given. */
  line: number;
  says: string;
}
export interface Form {
  items: Item[];
  /** Notes for the margin by name: `[a phrase][^name]` in the text, `[^name]: the note` anywhere in the source. */
  notes: Map<string, string>;
  faults: Fault[];
}

const ONE = /^::(atom|problem|check|proofs|drills)\s+(\S+)\s*$/;
/** `::live pairs group=z12 h=0 k=1`; a list is written `set=0,4,8`. */
const LIVE = /^::live\s+([\w-]+(?:\/[\w-]+)?)((?:\s+[\w-]+=\S+)*)\s*$/;
/** `::bench <atom>`, with `carry` where the reader has drawn a step; `::worlds statement` and `::worlds proof`. */
const BENCH = /^::bench\s+(\S+)(\s+carry)?\s*$/;
const WORLDS = /^::worlds\s+(statement|proof)\s*$/;
const PLACE = /^::(neighbours|techniques)\s*$/;
/** `:::live <name>`, `:::figure <name>`, `:::aloud`, `:::atom <id> | <title>`, `:::claim <name> | <title>`, `:::pause`, `:::pause yes`, `:::note`, `:::write <name> <size> | <title>` and `:::recall <name>`, each closed by a line `:::`. */
const BOX = /^:::(atom|pause|note|write|recall|claim|live|figure|aloud)(?:\s+([^\s|]+))?(?:\s+(line|short|proof))?(?:\s*\|\s*(.+?))?\s*$/;
/** What opens a part of a box. `+++ another hint` stands in one text, and is taken for a part of the answer. */
const PART = /^\+\+\+(?: hint| another hint)?$/;
const opensPart = (kind: string, l: string) => (kind === "write" ? PART.test(l) : (kind === "pause" || kind === "claim") && l === "+++");
const NAMELESS = new Set(["pause", "note", "aloud"]);
const NOTE = /^\[\^([\w-]+)\]:\s*([\s\S]*?)(?=\n\s*\n(?! {2})|(?![\s\S]))/gm;
const CUE = /\[((?:\$[^$]*\$|[^\]$[])+)\]\[\^([\w-]+)\]/g;

const value = (v: string): unknown => (v.includes(",") ? v.split(",").map(value) : /^-?\d+$/.test(v) ? Number(v) : v);

function lineItem(l: string): Item | null {
  let m = ONE.exec(l);
  if (m) return m[1] === "atom" || m[1] === "problem" ? { type: m[1], id: m[2] } : { type: m[1] as "check", name: m[2] };
  if ((m = PLACE.exec(l))) return { type: m[1] as "neighbours" };
  if ((m = LIVE.exec(l))) return { type: "live", name: m[1], state: Object.fromEntries(m[2].trim().split(/\s+/).filter(Boolean).map((p) => [p.slice(0, p.indexOf("=")), value(p.slice(p.indexOf("=") + 1))])) };
  if ((m = BENCH.exec(l))) return { type: "bench", atom: m[1], carry: !!m[2] };
  if ((m = WORLDS.exec(l))) return { type: "worlds", proof: m[1] === "proof" };
  return null;
}

function boxItem([, kind, name = "", size, title = ""]: RegExpExecArray, text: string): Item {
  if (kind === "write") {
    // The question, then hints after `+++ hint`, then one good answer after `+++`.
    const [ask, ...rest] = text.split(/^(?=\+\+\+)/m);
    const isHint = (t: string) => /^\+\+\+ hint/.test(t);
    return {
      type: "write",
      name,
      size: (size as Size | undefined) ?? "proof",
      title,
      text: ask,
      hints: rest.filter(isHint).map((t) => t.replace(/^\+\+\+ hint/, "")),
      answers: rest.filter((t) => !isHint(t)).map((t) => t.replace(/^\+\+\+/, "")),
      raw: text,
    };
  }
  if (kind === "pause" || kind === "claim") {
    const [first, second = ""] = text.split(/^\+\+\+$/m);
    return kind === "claim" ? { type: "claim", name, title, text: first, proof: second } : { type: "pause", text: first, answer: second, ...(name === "yes" || name === "no" ? { yes: name === "yes" } : {}) };
  }
  if (kind === "atom") return { type: "told", id: name, title, text };
  if (kind === "note" || kind === "aloud") return { type: kind, text };
  return { type: kind === "live" ? "said" : (kind as "recall" | "figure"), name, text };
}

export function formOf(source: string): Form {
  const notes = new Map<string, string>();
  const faults: Fault[] = [];
  // A note leaves its lines behind, empty, for the count of lines.
  const at: number[] = [];
  let last = 0;
  let count = 1;
  let text = "";
  const add = (s: string) => {
    text += s;
    for (const c of s) if (c === "\n") at.push(++count);
  };
  at.push(1);
  for (const m of source.matchAll(NOTE)) {
    add(source.slice(last, m.index));
    notes.set(m[1], m[2].replace(/^ {2}/gm, ""));
    for (const [i, l] of m[0].slice(m[0].indexOf(":") + 1).split("\n").entries()) if (/^\s*::/.test(l)) faults.push({ line: count + i, says: `${l.trim()} stands in a note, which can hold no mark` });
    count += m[0].split("\n").length - 1;
    last = m.index + m[0].length;
  }
  add(source.slice(last));

  const items: Item[] = [];
  const lines = text.split("\n");
  let prose: string[] = [];
  const flush = () => {
    if (prose.join("").trim()) items.push({ type: "prose", text: prose.join("\n") });
    prose = [];
  };
  const put = (i: Item) => {
    flush();
    items.push(i);
  };
  /** Boxes with an unknown name that are still open: the words in them are shown, and the line that closes them is not. */
  let strange = 0;
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i];
    const box = BOX.exec(l);
    if (box) {
      const from = i;
      if (!box[2] && !NAMELESS.has(box[1])) faults.push({ line: at[from], says: `:::${box[1]} needs a name` });
      const body: string[] = [];
      while (++i < lines.length && lines[i].trim() !== ":::") {
        if (lines[i].startsWith("::")) faults.push({ line: at[i], says: `${lines[i].trim()} stands inside the box of line ${at[from]}, which is not closed before it` });
        if (lines[i].startsWith("+++") && !opensPart(box[1], lines[i])) faults.push({ line: at[i], says: `“${lines[i]}” opens no part of the box of line ${at[from]}` });
        body.push(lines[i]);
      }
      if (i >= lines.length) faults.push({ line: at[from], says: `${l.trim()} is never closed by a line :::` });
      put(boxItem(box, body.join("\n")));
      continue;
    }
    const one = lineItem(l);
    if (one) {
      put(one);
      continue;
    }
    if (!l.startsWith("::")) {
      prose.push(l);
      continue;
    }
    if (l.trim() === ":::" && strange) {
      strange--;
      flush();
      continue;
    }
    if (/^:::\s*\w/.test(l)) strange++;
    faults.push({ line: at[i], says: l.trim() === ":::" ? "::: closes a box that was never opened" : `${l.trim()} is no mark that the site knows, or not written as it should be` });
    put({ type: "unknown", line: l.trim() });
  }
  flush();
  return { items, notes, faults };
}

/** The text with each phrase that has a note given to `cue`. */
export const withCues = (text: string, cue: (phrase: string, name: string) => string) => text.replace(CUE, (_, phrase: string, name: string) => cue(phrase, name));

/** The text as one reads it from top to bottom: each paragraph, and after it the notes that hang on its phrases. */
export function withNotes(text: string, notes: Map<string, string>, say: (note: string, phrase: string) => string): string {
  return text
    .split(/(\n\s*\n)/)
    .map((p) => {
      const own: string[] = [];
      const said = withCues(p, (phrase, name) => {
        const note = notes.get(name);
        if (note) own.push(say(note, phrase));
        return phrase;
      }).replace(/\[\^([\w-]+)\]/g, (cue, name: string) => {
        // Written without a phrase, which the page does not understand.
        const note = notes.get(name);
        if (note) own.push(say(note, ""));
        return note ? "" : cue;
      });
      return [said, ...own].join("\n\n");
    })
    .join("");
}

/** The ids of the atoms and problems that are shown, in the order of the page. */
export const shownBy = (items: Item[]) => [...new Set(items.flatMap((i) => (i.type === "atom" || i.type === "problem" || i.type === "told" ? [i.id] : [])))];

/** The words of an item as they stand on the page, without pictures, and without the hints and answers of an exercise. */
export function wordsOf(i: Item, notes: Form["notes"]): string {
  const said = (t: string) => withNotes(t, notes, (note) => note);
  switch (i.type) {
    case "prose":
    case "told":
    case "write":
    case "recall":
    case "said":
    case "figure":
      return said(i.text);
    case "note":
    case "aloud":
      return i.text;
    case "pause":
      return `${said(i.text)}\n\n${said(i.answer)}`;
    case "claim":
      return `${said(i.text)}\n\n${said(i.proof)}`;
    default:
      return "";
  }
}
