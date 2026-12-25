// An answer as a teacher gives it back: the learner's own words, with marks at the passages that the
// remarks are about, slips mended above the line, and each note placed where its passage ends.
import { checkedText, inWords } from "../handwriting/lines.ts";
import type { Remark } from "./review";
import type { ReadLine, Written } from "./store";
import { piecesOf, sliceToHtml, type Piece } from "./words.ts";

export type Kind = Remark["kind"];
export type Part =
  | { type: "words"; html: string; mark: Kind | null }
  /** Struck out, with what should stand there above it. Either may be empty: a word too few, or one too many. */
  | { type: "slip"; was: string; now: string }
  /** The place of a remark, by its number in the list. */
  | { type: "note"; of: number };
export type Block = { type: "words"; parts: Part[] } | { type: "ink"; line: ReadLine; mark: Kind | null; slips: { was: string; now: string }[]; notes: number[] };
export interface Marked {
  blocks: Block[];
  /** Remarks about something that is missing altogether. */
  atEnd: number[];
}

interface Range {
  from: number;
  to: number;
}
const meet = (a: Range, b: Range) => a.from < b.to && b.from < a.to;

/** The part of a passage that a correction changes, in whole words. */
function change(quote: string, fix: string): Range & { by: string } {
  const [a, b] = [quote.split(/(\s+)/), fix.trim().split(/(\s+)/)];
  const most = Math.min(a.length, b.length);
  let start = 0;
  while (start < most && a[start] === b[start]) start++;
  let end = 0;
  while (end < most - start && a.at(-1 - end) === b.at(-1 - end)) end++;
  const long = (words: string[]) => words.join("").length;
  const [from, to, by] = [long(a.slice(0, start)), quote.length - long(a.slice(a.length - end)), b.slice(start, b.length - end).join("")];
  // Of a word too many the word is struck out, and not the space beside it.
  const cut = quote.slice(from, to);
  return by || !cut.trim() ? { from, to, by } : { from: from + cut.length - cut.trimStart().length, to: from + cut.trimEnd().length, by };
}
/** Whether a slip was mended in the mathematics and not only in the language: then the reader is asked to look again. */
export function mendsMaths(r: Remark): boolean {
  if (r.kind !== "slip" || !r.fix) return false;
  const c = change(r.quote, r.fix);
  return /\d/.test(r.quote.slice(c.from, c.to) + c.by) || piecesOf(r.quote).some((p) => meet(p, c)) || piecesOf(c.by).length > 0;
}
/** A formula is marked whole: half of one cannot be set. */
function whole(r: Range, pieces: Piece[]): Range {
  const cut = pieces.filter((p) => (r.from === r.to ? p.from < r.from && r.from < p.to : meet(r, p)));
  return { from: Math.min(r.from, ...cut.map((p) => p.from)), to: Math.max(r.to, ...cut.map((p) => p.to)) };
}

type Mend = Range & { was: string; now: string };
/** The slips, in order. Those in one formula are mended together. */
function mends(source: string, remarks: Remark[], pieces: Piece[]): Mend[] {
  const edits = remarks
    .flatMap((r) => {
      const at = r.kind === "slip" && r.quote && r.fix ? source.indexOf(r.quote) : -1;
      if (at < 0) return [];
      const c = change(r.quote, r.fix!);
      return [{ from: at + c.from, to: at + c.to, by: c.by }];
    })
    .sort((a, b) => a.from - b.from || a.to - b.to)
    .filter((e, i, all) => !all.slice(0, i).some((o) => meet(o, e) || o.from === e.from));
  const out: (Range & { edits: typeof edits })[] = [];
  for (const e of edits) {
    const r = whole(e, pieces);
    const last = out.at(-1);
    if (last && r.from < last.to) (last.to = Math.max(last.to, r.to)), last.edits.push(e);
    else out.push({ ...r, edits: [e] });
  }
  return out.map(({ from, to, edits }) => {
    let now = "";
    let at = from;
    for (const e of edits) (now += source.slice(at, e.from) + e.by), (at = e.to);
    now += source.slice(at, to);
    const inline = (s: string) => sliceToHtml(s, piecesOf(s).map((p) => ({ ...p, display: false })), 0, s.length);
    return { from, to, was: inline(source.slice(from, to).trim()), now: inline(now.trim()) };
  });
}

const WORST: Kind[] = ["error", "gap", "unclear"];
const worst = (kinds: Kind[]) => WORST.find((k) => kinds.includes(k)) ?? null;

/** `answer` is the one on the page: where it is still what was reviewed, its handwriting is shown and not its words. */
export function markedUp(source: string, remarks: Remark[], answer: Written = { source, hand: null }): Marked {
  const pieces = piecesOf(source);
  const slips = mends(source, remarks, pieces);
  const placed = remarks.flatMap((r, of) => {
    const from = r.kind === "slip" || !r.quote ? -1 : source.indexOf(r.quote);
    return from < 0 ? [] : [{ ...whole({ from, to: from + r.quote.length }, pieces), kind: r.kind, of }];
  });
  const atEnd = remarks.flatMap((r, of) => (r.kind === "slip" || placed.some((p) => p.of === of) ? [] : [of]));

  const written = inWords(answer) === source ? checkedText(answer.hand) : "";
  const typed = source.length - written.length;
  const blocks: Block[] = [];

  const paragraph = (from: number, to: number) => {
    const cuts = [from, to, ...[...placed, ...slips].flatMap((r) => [r.from, r.to])].filter((n) => n >= from && n <= to);
    const at = [...new Set(cuts)].sort((a, b) => a - b);
    const parts: Part[] = [];
    at.forEach((a, i) => {
      for (const p of placed) if (p.to === a && a > from) parts.push({ type: "note", of: p.of });
      for (const s of slips) if (s.from === a && (s.to > a || a > from || from === 0)) if (s.to <= to) parts.push({ type: "slip", was: s.was, now: s.now });
      const b = at[i + 1];
      if (b === undefined || slips.some((s) => s.from <= a && b <= s.to)) return;
      parts.push({ type: "words", html: sliceToHtml(source, pieces, a, b), mark: worst(placed.filter((p) => p.from <= a && b <= p.to).map((p) => p.kind)) });
    });
    if (parts.length) blocks.push({ type: "words", parts });
  };
  let start = 0;
  for (const text of source.slice(0, typed).split(/(\n\s*\n)/)) {
    const lead = text.length - text.trimStart().length;
    if (text.trim()) paragraph(start + lead, start + lead + text.trim().length);
    start += text.length;
  }

  if (written) {
    let at = typed;
    for (const line of answer.hand!.read!.lines) {
      const text = line.text.trim();
      if (!text) {
        blocks.push({ type: "ink", line, mark: null, slips: [], notes: [] });
        continue;
      }
      const from = source.indexOf(text, at);
      const to = (at = from + text.length);
      const here = placed.filter((p) => meet(p, { from, to }));
      blocks.push({
        type: "ink",
        line,
        mark: worst(here.map((p) => p.kind)),
        slips: slips.filter((s) => s.from >= from && s.from <= to),
        // A remark on several lines stands under the last of them.
        notes: placed.filter((p) => p.to > from && p.to <= to).map((p) => p.of),
      });
    }
  }
  return { blocks, atEnd };
}
