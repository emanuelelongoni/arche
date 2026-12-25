// Handwriting as lines: which strokes stand together, and what has been read of them. A reading
// belongs to strokes and never to a place on the paper, so what the reader has checked stays checked
// when other lines are written, rubbed out or moved.
import type { Hand, Pt, Read, ReadLine, Written } from "../study/store";

const names = new WeakMap<Pt[], string>();
/** The name of a stroke, made from where it runs. */
export function nameOf(s: Pt[]): string {
  let name = names.get(s);
  if (!name) {
    let h = 5381;
    let g = 52711;
    for (const p of s)
      for (const v of p) {
        const n = Math.round(v * 100);
        h = (h * 33) ^ n;
        g = (g * 31) ^ n;
      }
    names.set(s, (name = (h >>> 0).toString(36) + (g >>> 0).toString(36)));
  }
  return name;
}

interface Band {
  top: number;
  low: number;
  strokes: Pt[][];
}
/**
 * The strokes in rows, from the top. It need not be right: a fraction may come out as three rows, and
 * a tall bracket may join two. Whoever reads them says which rows belong together.
 */
export function rowsOf(strokes: Pt[][]): Pt[][][] {
  const boxes = strokes.map((s) => {
    const [xs, ys] = [s.map((p) => p[0]), s.map((p) => p[1])];
    const [top, low] = [Math.min(...ys), Math.max(...ys)];
    return { s, top, low, mid: (top + low) / 2, small: low - top < 12 && Math.max(...xs) - Math.min(...xs) < 36 };
  });
  const bands: Band[] = [];
  const far = (b: Band, y: number) => Math.max(b.top - y, y - b.low, 0);
  for (const { s, top, low, mid } of boxes.filter((b) => !b.small).sort((a, b) => a.mid - b.mid)) {
    const b = bands.find((b) => {
      const shared = Math.min(b.low, low) - Math.max(b.top, top);
      return (mid >= b.top && mid <= b.low) || shared > 0.5 * Math.min(b.low - b.top, low - top);
    });
    if (b) (b.strokes.push(s), (b.top = Math.min(b.top, top)), (b.low = Math.max(b.low, low)));
    else bands.push({ top, low, strokes: [s] });
  }
  // Dots, bars and signs of equality go with the row they are nearest to.
  for (const { s, top, low, mid } of boxes.filter((b) => b.small).sort((a, b) => a.mid - b.mid)) {
    const near = bands.reduce<Band | null>((m, b) => (!m || far(b, mid) < far(m, mid) ? b : m), null);
    if (near && far(near, mid) < 16) near.strokes.push(s);
    else bands.push({ top, low, strokes: [s] });
  }
  return bands.sort((a, b) => a.top + a.low - b.top - b.low).map((b) => b.strokes);
}

/** What a model says of the rows: one entry for each line of writing, with the numbers of its rows from 1. */
export interface Said {
  rows: number[];
  text: string;
  unsure: boolean;
  other: string;
}
/** Every row ends in exactly one line. A row of which nothing was said is shown to the reader as unread. */
export function linesFrom(rows: Pt[][][], said: Said[]): ReadLine[] {
  const lines: { rows: Set<number>; said: Said[] }[] = [];
  for (const x of said) {
    const own = new Set(x.rows.filter((n) => Number.isInteger(n) && n >= 1 && n <= rows.length));
    // Without a row it cannot be shown beside any ink, so it goes with the line before it.
    if (!own.size) {
      if (!x.text.trim()) continue;
      if (lines.length) lines.at(-1)!.said.push({ ...x, unsure: true });
      else lines.push({ rows: new Set([1]), said: [{ ...x, unsure: true }] });
      continue;
    }
    const meets = lines.filter((l) => [...own].some((n) => l.rows.has(n)));
    const into = meets[0] ?? { rows: new Set<number>(), said: [] };
    if (!meets.length) lines.push(into);
    for (const l of meets.slice(1)) {
      l.rows.forEach((n) => into.rows.add(n));
      into.said.push(...l.said);
      lines.splice(lines.indexOf(l), 1);
    }
    own.forEach((n) => into.rows.add(n));
    into.said.push(x);
  }
  rows.forEach((_, i) => lines.some((l) => l.rows.has(i + 1)) || lines.push({ rows: new Set([i + 1]), said: [{ rows: [i + 1], text: "", unsure: true, other: "" }] }));
  return lines
    .sort((a, b) => Math.min(...a.rows) - Math.min(...b.rows))
    .map((l) => {
      const text = l.said.map((x) => x.text.trim()).filter(Boolean).join("\n");
      const other = l.said.length === 1 ? l.said[0].other.trim() : "";
      return { ink: [...l.rows].flatMap((n) => rows[n - 1].map(nameOf)), text, said: text, unsure: l.said.some((x) => x.unsure), other: other === text ? "" : other };
    });
}

const sameInk = (a: string[], b: string[]) => a.length === b.length && new Set([...a, ...b]).size === new Set(a).size;
/** A new reading, in which the lines whose ink has not changed stay as the reader left them. */
export const renew = (was: Read | undefined, lines: ReadLine[]): Read => ({ checked: false, lines: lines.map((l) => was?.lines.find((o) => (was.checked || o.text !== o.said) && sameInk(o.ink, l.ink)) ?? l) });

/** Whether all the ink there is, and no other, has been read. */
export function isRead(h: Hand | null | undefined): boolean {
  return !!h?.read && h.strokes.length > 0 && sameInk(h.read.lines.flatMap((l) => l.ink), h.strokes.map(nameOf));
}
/** The strokes of some lines. */
export const inkOf = (h: Hand, lines: ReadLine[]): Pt[][] => {
  const of = new Set(lines.flatMap((l) => l.ink));
  return h.strokes.filter((s) => of.has(nameOf(s)));
};
/** What was read, once the reader has said that it is what they wrote. */
export const checkedText = (h: Hand | null | undefined): string => (h?.read?.checked && isRead(h) ? h.read.lines.map((l) => l.text.trim()).filter(Boolean).join("\n") : "");
/** An answer in words: what was typed, and below it the handwriting as far as it has been checked. */
export function inWords(a: Written): string {
  const hand = checkedText(a.hand);
  return !hand ? a.source : a.source.trim() ? `${a.source.trim()}\n\n${hand}` : hand;
}
const flat = (s: string) => s.replace(/\s+/g, " ").trim();
/** The lines in which a passage of that text stands, or none. */
export function linesWith(h: Hand | null | undefined, quote: string): ReadLine[] {
  const want = flat(quote);
  if (!want || !checkedText(h)) return [];
  const lines = h!.read!.lines.filter((l) => l.text.trim());
  for (let n = 1; n <= lines.length; n++)
    for (let i = 0; i + n <= lines.length; i++) if (flat(lines.slice(i, i + n).map((l) => l.text).join(" ")).includes(want)) return lines.slice(i, i + n);
  return [];
}

// ── Changing what is on the paper ─────────────────────────────────────────────────────────────

/** One thing done on the paper. Where strokes were moved, those added are those cut, in the same order. */
export interface Step {
  add: Pt[][];
  cut: Pt[][];
  moved?: boolean;
}
export const back = (s: Step): Step => ({ add: s.cut, cut: s.add, moved: s.moved });
/** Does it by the strokes and not by the state before, so that what came from another device meanwhile stays. */
export function doStep(h: Hand, s: Step): Hand {
  const gone = new Set(s.cut.map(nameOf));
  const known = new Set(h.strokes.map(nameOf));
  const strokes = [...h.strokes.filter((x) => !gone.has(nameOf(x))), ...s.add.filter((x) => !known.has(nameOf(x)))];
  const out: Hand = { ...h, strokes };
  if (s.moved && h.read) {
    const to = new Map(s.cut.map((x, i) => [nameOf(x), nameOf(s.add[i])]));
    out.read = { ...h.read, lines: h.read.lines.map((l) => ({ ...l, ink: l.ink.map((n) => to.get(n) ?? n) })) };
  }
  return out;
}
/** Moves everything below a height down. Whole rows move, so that no letter is torn. */
export function room(h: Hand, y: number, by: number): Step {
  const cut = rowsOf(h.strokes).filter((row) => {
    const ys = row.flat().map((p) => p[1]);
    return (Math.min(...ys) + Math.max(...ys)) / 2 > y;
  }).flat();
  return { cut, add: cut.map((s) => s.map(([x, v, p]): Pt => [x, Math.round((v + by) * 10) / 10, p])), moved: true };
}
/** The strokes that pass within `reach` of a point. */
export const touching = (strokes: Pt[][], x: number, y: number, reach: number) =>
  strokes.filter((s) =>
    s.some((q, i) => {
      const o = s[Math.max(0, i - 1)];
      const [dx, dy] = [q[0] - o[0], q[1] - o[1]];
      const along = dx || dy ? Math.min(1, Math.max(0, ((x - o[0]) * dx + (y - o[1]) * dy) / (dx * dx + dy * dy))) : 0;
      return Math.hypot(o[0] + along * dx - x, o[1] + along * dy - y) < reach;
    }),
  );
