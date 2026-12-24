// A copy of everything written, as a file, and the way back. Nothing here touches the browser's
// database: store.ts does. Bringing a copy back only ever adds, so it cannot cost the reader anything.
import type { Ask, Hand, Paper, Pt, Stroke, Thing, Written } from "./store";

/** The form of a record. Raise it when the form changes, and add to `upgrade` the step from the one before. */
export const VERSION = 1;
const MARK = "arche-study";

/** A record as this version writes it, from one stored by any earlier version. Records from before versions are of the first. */
export function upgrade(p: Paper): Paper {
  return p.v === VERSION ? p : { ...p, v: VERSION };
}

export const isWritten = (a?: Written) => !!a && (!!a.source.trim() || !!a.hand?.strokes.length);
export const isEmpty = (p: Paper) => !p.strokes.length && !p.things.length && !isWritten(p.answer);

export function toFile(papers: Paper[]): string {
  // A page or a solution once opened and left empty is nothing to keep; an empty whiteboard was made on purpose.
  const some = papers.filter((p) => !/^(page|answer):/.test(p.id) || !isEmpty(p));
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
const isId = (x: unknown): x is string => isText(x) && (/^(board:[\w-]+|answer:[\w.-]+(\/[\w.-]+)*)$/.test(x) || (/^(page|kept):/.test(x) && isPlace(x.slice(5))));
const isHand = (x: unknown): x is Hand => isRaw(x) && isNumber(x.width) && isNumber(x.height) && Array.isArray(x.strokes) && x.strokes.every(isPts);
const isAnswer = (x: unknown): x is Written => isRaw(x) && isText(x.source) && (x.hand === null || isHand(x.hand));
const isAsk = (x: unknown): x is Ask => isRaw(x) && isPlace(x.page) && (x.size === "line" || x.size === "short" || x.size === "proof") && (x.question === undefined || isText(x.question));
const isPlaced = (x: unknown): x is Raw => isRaw(x) && isText(x.id) && isText(x.at) && (x.quote === undefined || isText(x.quote));
const isStroke = (x: unknown): x is Stroke =>
  isPlaced(x) && (x.tool === "pen" || x.tool === "marker") && (x.ink === "ink" || x.ink === "canopy" || x.ink === "clay") && isNumber(x.size) && isPts(x.pts);
const isThing = (x: unknown): x is Thing => {
  if (!isPlaced(x) || !isNumber(x.x) || !isNumber(x.y)) return false;
  if (x.type === "text") return isAnswer(x);
  if (x.type === "board") return isText(x.board) && x.board.startsWith("board:") && isId(x.board);
  if (x.type === "link") return isPlace(x.href) && isText(x.title) && isText(x.kind);
  return x.type === "object" && isText(x.name);
};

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
  const sound = <T>(list: unknown, is: (x: unknown) => x is T): T[] => {
    if (!Array.isArray(list)) return lost++, [];
    const good = list.filter(is);
    lost += list.length - good.length;
    return good;
  };
  const papers: Paper[] = [];
  for (const p of file.papers as unknown[]) {
    if (!isRaw(p) || !isId(p.id) || !isText(p.title) || !isNumber(p.made) || !isNumber(p.changed)) {
      lost++;
      continue;
    }
    const paper: Paper = { id: p.id, title: p.title, strokes: sound(p.strokes, isStroke), things: sound(p.things, isThing), made: p.made, changed: p.changed };
    if (isNumber(p.v)) paper.v = p.v;
    if (isText(p.parent)) paper.parent = p.parent;
    if (isText(p.kind)) paper.kind = p.kind;
    if (isAnswer(p.answer)) paper.answer = p.answer;
    else if (p.answer !== undefined) lost++;
    if (isAsk(p.ask)) paper.ask = p.ask;
    papers.push(upgrade(paper));
  }
  return { papers, lost };
}

// ── Putting a copy together with what is here ─────────────────────────────────────────────────

const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
const sameAnswer = (a: Written, b: Written) => a.source.trim() === b.source.trim() && same(a.hand?.strokes ?? [], b.hand?.strokes ?? []);
const nameOf = (s: string) => {
  let h = 5381;
  for (let i = 0; i < s.length; i++) h = ((h * 33) ^ s.charCodeAt(i)) >>> 0;
  return h.toString(36);
};

/**
 * What has to be stored for everything in the copy to be here too. Strokes and things are known by
 * their ids, and of two forms of one thing the later stays. Two different solutions of one problem
 * cannot both stand under it: the later does, and the other is put on a whiteboard.
 */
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
    const [late, early] = got.changed > have.changed ? [got, have] : [have, got];
    const both = <T extends { id: string }>(a: T[], b: T[]) => {
      const ids = new Set(a.map((x) => x.id));
      return [...a, ...b.filter((x) => !ids.has(x.id))];
    };
    const p: Paper = { ...early, ...late, strokes: both(late.strokes, early.strokes), things: both(late.things, early.things), made: Math.min(late.made, early.made) };
    if (isWritten(early.answer) && !isWritten(late.answer)) p.answer = early.answer;
    if (isWritten(early.answer) && isWritten(late.answer) && !sameAnswer(early.answer!, late.answer!)) {
      const other = early.answer!;
      // The name comes from what is on it, so that the same copy brought back twice makes one whiteboard.
      const id = `board:other-${nameOf(early.id + other.source.trim() + JSON.stringify(other.hand?.strokes ?? []))}`;
      if (!known.has(id)) put({ v: VERSION, id, title: `Another solution: ${early.title}`, strokes: [], things: [{ id: "solution", at: "", x: 0, y: 0, type: "text", ...other }], made: early.made, changed: early.changed });
    }
    const { made: _, ...now } = p;
    const { made: __, ...before } = have;
    // Compared without regard to the order in which the fields happen to stand.
    if (Object.keys(now).some((k) => !same(now[k as keyof typeof now], before[k as keyof typeof before]))) put(p);
  }
  return [...changed.values()];
}
