// A copy of everything written, as a file, and the way back. Nothing here touches the browser's
// database: store.ts does. Bringing a copy back only ever adds, so it cannot cost the reader anything.
import type { Anchor } from "../anchor";
import type { Ask, Hand, Paper, Pt, Read as Reading, Stroke, Thing, Written } from "./store";

/** The form of a record. Raise it when the form changes, and add to `upgrade` the step from the one before. */
export const VERSION = 2;
const MARK = "arche-study";

/** A record as this version writes it, from one stored by any earlier version. Records from before versions are of the first. The second added marks among the things, and changed nothing else. */
export function upgrade(p: Paper): Paper {
  return p.v === VERSION ? p : { ...p, v: VERSION };
}

export const isWritten = (a?: Written) => !!a && (!!a.source.trim() || !!a.hand?.strokes.length);
export const isEmpty = (p: Paper) => !p.strokes.length && !p.things.length && !isWritten(p.answer);

/** A page or a solution once opened and left empty is nothing to keep; an empty whiteboard was made on purpose. */
export const isWorth = (p: Paper) => !/^(page|answer):/.test(p.id) || !isEmpty(p);

export function toFile(papers: Paper[]): string {
  const some = papers.filter(isWorth);
  return JSON.stringify({ file: MARK, v: VERSION, made: new Date().toISOString(), papers: some.map(upgrade) });
}

// ── Reading a file. It may be damaged, or not ours, so everything in it is looked at ──────────

type Raw = Record<string, unknown>;
const isRaw = (x: unknown): x is Raw => typeof x === "object" && x !== null && !Array.isArray(x);
const isNumber = (x: unknown): x is number => typeof x === "number" && Number.isFinite(x);
const isText = (x: unknown): x is string => typeof x === "string";
const isPts = (x: unknown): x is Pt[] => Array.isArray(x) && x.length > 0 && x.every((p) => Array.isArray(p) && p.length === 3 && p.every(isNumber));
/** A place on this site, and nothing that a browser would take for another. */
const isPlace = (x: unknown): x is string => isText(x) && /^\/(?![/\\])/.test(x);
const isId = (x: unknown): x is string => isText(x) && (/^(board:[\w-]+|done:[\w-]+|answer:[\w.-]+(\/[\w.-]+)*|set:[\w-]+)$/.test(x) || (/^(page|kept):/.test(x) && isPlace(x.slice(5))));
const isHand = (x: unknown): x is Hand => isRaw(x) && isNumber(x.width) && isNumber(x.height) && Array.isArray(x.strokes) && x.strokes.every(isPts);
const isReading = (x: unknown): x is Reading =>
  isRaw(x) && typeof x.checked === "boolean" && Array.isArray(x.lines) &&
  x.lines.every((l) => isRaw(l) && Array.isArray(l.ink) && l.ink.every(isText) && isText(l.text) && isText(l.said) && isText(l.other) && typeof l.unsure === "boolean");
/** What was read of the handwriting can be read again, so a damaged reading is left out and the ink stays. */
const withSound = <T extends Written>(a: T): T => {
  if (!a.hand || a.hand.read === undefined || isReading(a.hand.read)) return a;
  const { read: _, ...hand } = a.hand;
  return { ...a, hand };
};
const isAnswer = (x: unknown): x is Written => isRaw(x) && isText(x.source) && (x.hand === null || isHand(x.hand));
const isAsk = (x: unknown): x is Ask => isRaw(x) && isPlace(x.page) && (x.size === "line" || x.size === "short" || x.size === "proof") && (x.question === undefined || isText(x.question));
const isPlaced = (x: unknown): x is Raw => isRaw(x) && isText(x.id) && isText(x.at) && (x.quote === undefined || isText(x.quote));
const isInk = (x: unknown) => x === "ink" || x === "canopy" || x === "clay";
const isStroke = (x: unknown): x is Stroke =>
  isPlaced(x) && (x.tool === "pen" || x.tool === "marker") && isInk(x.ink) && isNumber(x.size) && isPts(x.pts);
const isAnchor = (x: unknown): x is Anchor =>
  isRaw(x) && [x.kind, x.quote, x.before, x.after, x.way].every(isText) && (x.heading === null || isText(x.heading));
const isThing = (x: unknown): x is Thing => {
  if (!isPlaced(x) || !isNumber(x.x) || !isNumber(x.y)) return false;
  if (x.type === "text") return isAnswer(x);
  if (x.type === "mark") return isAnswer(x) && isInk(x.ink) && (x.anchor === undefined || isAnchor(x.anchor));
  if (x.type === "board") return isText(x.board) && x.board.startsWith("board:") && isId(x.board);
  if (x.type === "link") return isPlace(x.href) && isText(x.title) && isText(x.kind);
  return x.type === "object" && isText(x.name);
};

/** One record, with what is sound in it, and how many parts of it were not. */
export function readPaper(p: unknown): { paper: Paper | null; lost: number } {
  if (!isRaw(p) || !isId(p.id) || !isText(p.title) || !isNumber(p.made) || !isNumber(p.changed)) return { paper: null, lost: 1 };
  let lost = 0;
  const sound = <T>(list: unknown, is: (x: unknown) => x is T): T[] => {
    if (!Array.isArray(list)) return lost++, [];
    const good = list.filter(is);
    lost += list.length - good.length;
    return good;
  };
  const paper: Paper = { id: p.id, title: p.title, strokes: sound(p.strokes, isStroke), things: sound(p.things, isThing).map((t) => (t.type === "text" || t.type === "mark" ? withSound(t) : t)), made: p.made, changed: p.changed };
  if (isNumber(p.v)) paper.v = p.v;
  if (isText(p.parent)) paper.parent = p.parent;
  if (isText(p.kind)) paper.kind = p.kind;
  if (isAnswer(p.answer)) paper.answer = withSound(p.answer);
  else if (p.answer !== undefined) lost++;
  if (isAsk(p.ask)) paper.ask = p.ask;
  return { paper: upgrade(paper), lost };
}

export type Read = { papers: Paper[]; /** Records, strokes and things that could not be read. */ lost: number } | { fault: string };

export function fromFile(text: string): Read {
  let file: unknown;
  try {
    file = JSON.parse(text);
  } catch {
    return { fault: "This file could not be read. It may be damaged, or not a copy from Archē." };
  }
  if (!isRaw(file) || file.file !== MARK || !Array.isArray(file.papers) || !isNumber(file.v)) return { fault: "This is not a copy from Archē." };
  if (file.v > VERSION) return { fault: "This copy was made by a newer version of the site. Reload this page and try again." };
  let lost = 0;
  const papers: Paper[] = [];
  for (const raw of file.papers as unknown[]) {
    const read = readPaper(raw);
    lost += read.lost;
    if (read.paper) papers.push(read.paper);
  }
  return { papers, lost };
}

// ── Putting a copy together with what is here ─────────────────────────────────────────────────

const same = (a: unknown, b: unknown) => a === b || JSON.stringify(a) === JSON.stringify(b);
const sameAnswer = (a: Written, b: Written) => a.source.trim() === b.source.trim() && same(a.hand?.strokes ?? [], b.hand?.strokes ?? []);
const nameOf = (s: string) => {
  let h = 5381;
  for (let i = 0; i < s.length; i++) h = ((h * 33) ^ s.charCodeAt(i)) >>> 0;
  return h.toString(36);
};

/** Whether two forms of a record hold the same, whatever the order of their fields and whenever they were made. */
export function sameWork(a: Paper, b: Paper): boolean {
  const keys = new Set([...Object.keys(a), ...Object.keys(b)] as (keyof Paper)[]);
  keys.delete("made");
  keys.delete("changed");
  return [...keys].every((k) => same(a[k], b[k]));
}

/** The same record as `next`, made of the very strokes and things of `now` wherever they are equal, so that nothing is drawn or compared again. */
export function reuse(now: Paper, next: Paper): Paper {
  const old = <T extends { id: string }>(a: T[], b: T[]) => {
    const known = new Map(a.map((x) => [x.id, x]));
    return b.map((x) => (same(known.get(x.id), x) ? known.get(x.id)! : x));
  };
  return { ...next, strokes: old(now.strokes, next.strokes), things: old(now.things, next.things) };
}

/**
 * Two forms of one record put together, the record first. With the form both of them came from, what
 * only one side changed or took away is changed or taken away. Without it nothing is known to be taken
 * away, and everything on either side stays. Strokes and things are known by their ids; where both
 * sides changed one of them, the later form stays, and an earlier text is set below it. Two different
 * solutions of one problem cannot both stand under it: the later does, and the other is put on a
 * whiteboard, which follows the record.
 */
export function merge(base: Paper | undefined, a: Paper, b: Paper): [Paper, ...Paper[]] {
  const [late, early] = b.changed > a.changed ? [b, a] : [a, b];
  const both = <T extends { id: string }>(l: T[], e: T[], from: T[] | undefined, spare: (x: T, kept: T) => T[]) => {
    const inEarly = new Map(e.map((x) => [x.id, x]));
    const inLate = new Set(l.map((x) => x.id));
    const inBase = new Map(from?.map((x) => [x.id, x]));
    const out: T[] = [];
    for (const x of l) {
      const other = inEarly.get(x.id);
      const was = inBase.get(x.id);
      if (!other) {
        // Not on the other side: new here, or taken away there. What was changed here since stays.
        if (!was || !same(x, was)) out.push(x);
      } else if (same(x, other)) out.push(x);
      else if (was && same(x, was)) out.push(other);
      else out.push(x, ...(was && !same(other, was) ? spare(other, x) : []));
    }
    for (const x of e) if (!inLate.has(x.id) && (!inBase.has(x.id) || !same(x, inBase.get(x.id)))) out.push(x);
    return out;
  };
  const p = { ...early, ...late } as Paper;
  if (base) for (const k of ["title", "parent", "kind", "ask"] as const) if (same(late[k], base[k]) && early[k] !== undefined) Object.assign(p, { [k]: early[k] });
  p.strokes = both(late.strokes, early.strokes, base?.strokes, () => []);
  p.things = both<Thing>(late.things, early.things, base?.things, (x, kept) => {
    if ((x.type !== "text" && x.type !== "mark") || !isWritten(x) || (kept.type === x.type && sameAnswer(x, kept))) return [];
    return [{ ...x, id: `${x.id}-${nameOf(x.source + (x.hand?.strokes.length ? JSON.stringify(x.hand.strokes) : ""))}`, y: x.y + 60 }];
  });
  p.made = Math.min(late.made, early.made);
  const answers = (x?: Written, y?: Written) => (x && y ? sameAnswer(x, y) : !isWritten(x) && !isWritten(y));
  if (late.answer && early.answer && sameAnswer(late.answer, early.answer)) {
    // The same answer: they differ at most in what was read of the handwriting.
    if (base && same(late.answer, base.answer)) p.answer = early.answer;
  } else if (base && answers(late.answer, base.answer)) {
    if (early.answer) p.answer = early.answer;
  } else if (isWritten(early.answer) && !(base && answers(early.answer, base.answer))) {
    if (!isWritten(late.answer)) p.answer = early.answer;
    else if (!answers(early.answer, late.answer)) {
      const other = early.answer!;
      // The name comes from what is on it, so that the same two put together twice make one whiteboard.
      const id = `board:other-${nameOf(early.id + other.source.trim() + JSON.stringify(other.hand?.strokes ?? []))}`;
      return [p, { v: VERSION, id, title: `Another solution: ${early.title}`, strokes: [], things: [{ id: "solution", at: "", x: 0, y: 0, type: "text", ...other }], made: early.made, changed: early.changed }];
    }
  }
  return [p];
}

/** What has to be stored for everything in the copy to be here too. */
export function join(here: Paper[], copy: Paper[]): Paper[] {
  const known = new Map(here.map((p) => [p.id, p]));
  const changed = new Map<string, Paper>();
  const put = (p: Paper) => (known.set(p.id, p), changed.set(p.id, p));
  for (const got of copy) {
    const have = known.get(got.id);
    if (!have) {
      put(got);
      continue;
    }
    const [p, ...others] = merge(undefined, have, got);
    for (const o of others) if (!known.has(o.id)) put(o);
    if (p.changed !== have.changed || !sameWork(p, have)) put(p);
  }
  return [...changed.values()];
}
