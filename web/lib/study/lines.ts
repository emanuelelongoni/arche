// The words under a pencil, and the lines on which chosen words stand.

import { ASIDE } from "../anchor";

/** A place on the layer. */
export interface Bar {
  x: number;
  y: number;
  w: number;
  h: number;
}
/** Where one does not mark words: fields, buttons, and what the reader put on the page. */
const NOT = "[data-study], button, input, textarea, select, svg, canvas, style, script";

function caretAt(x: number, y: number): { node: Node; offset: number } | null {
  if (document.caretPositionFromPoint) {
    const p = document.caretPositionFromPoint(x, y);
    return p && { node: p.offsetNode, offset: p.offset };
  }
  // Safari, until lately.
  const r = (document as unknown as { caretRangeFromPoint?(x: number, y: number): Range | null }).caretRangeFromPoint?.(x, y);
  return r ? { node: r.startContainer, offset: r.startOffset } : null;
}

/** The word or the formula nearest to a point. With `reach`, only if it is at most so many pixels away. */
export function wordAt(x: number, y: number, reach?: number): Range | null {
  const at = caretAt(x, y);
  const el = at && (at.node instanceof Element ? at.node : at.node.parentElement);
  const formula = el?.closest(".katex");
  // A root sign is a drawing within a formula, and counts as the formula.
  if (!at || !el?.closest("main") || (formula?.parentElement ?? el).closest(NOT)) return null;
  const range = document.createRange();
  if (formula) range.selectNode(formula);
  else if (at.node instanceof Text) {
    const { data } = at.node;
    let [from, to] = [at.offset, at.offset];
    while (from > 0 && /\S/.test(data[from - 1])) from--;
    while (to < data.length && /\S/.test(data[to])) to++;
    if (from === to) return null;
    range.setStart(at.node, from);
    range.setEnd(at.node, to);
  } else return null;
  if (reach === undefined) return range;
  return barsOf(range).some((b) => x > b.x - reach && x < b.x + b.w + reach && y > b.y - reach && y < b.y + b.h + reach) ? range : null;
}

/** From one word to the other, whichever comes first. */
export function between(a: Range, b: Range): Range {
  const range = a.cloneRange();
  if (a.compareBoundaryPoints(Range.START_TO_START, b) > 0) range.setStart(b.startContainer, b.startOffset);
  if (a.compareBoundaryPoints(Range.END_TO_END, b) < 0) range.setEnd(b.endContainer, b.endOffset);
  return range;
}

/** One bar for each line of the words, in pixels of the window. The words of a formula are its boxes. */
export function barsOf(range: Range): Bar[] {
  const boxes: DOMRect[] = [];
  const root = range.commonAncestorContainer;
  const take = (node: Node) => {
    if (!range.intersectsNode(node)) return;
    if (node instanceof Text) {
      if (!/\S/.test(node.data)) return;
      const part = document.createRange();
      part.setStart(node, node === range.startContainer ? range.startOffset : 0);
      part.setEnd(node, node === range.endContainer ? range.endOffset : node.length);
      boxes.push(...part.getClientRects());
    } else if (node instanceof Element) {
      if (node.classList.contains("katex")) boxes.push(...[...node.querySelectorAll(".katex-html > .katex-base")].map((x) => x.getBoundingClientRect()));
      else if (!node.matches(NOT) && (!node.matches(ASIDE) || node.contains(range.startContainer))) node.childNodes.forEach(take);
    }
  };
  take((root instanceof Element ? root : root.parentElement!).closest(".katex") ?? root);
  const bars: Bar[] = [];
  for (const b of boxes) {
    if (b.width < 1 || b.height < 1) continue;
    const last = bars.at(-1);
    const same = last && Math.min(last.y + last.h, b.bottom) - Math.max(last.y, b.top) > Math.min(last.h, b.height) / 2 && b.left - (last.x + last.w) < 24 && b.right > last.x - 24;
    if (!same) {
      bars.push({ x: b.left, y: b.top, w: b.width, h: b.height });
      continue;
    }
    const [right, low] = [Math.max(last.x + last.w, b.right), Math.max(last.y + last.h, b.bottom)];
    last.x = Math.min(last.x, b.left);
    last.y = Math.min(last.y, b.top);
    last.w = right - last.x;
    last.h = low - last.y;
  }
  return bars;
}

/** The bars as one path, a little rounded. */
export const pathOf = (bars: Bar[]) =>
  bars
    .map(({ x, y, w, h }) => {
      const r = Math.min(3, w / 2);
      const n = (v: number) => v.toFixed(1);
      return `M${n(x - 2 + r)} ${n(y)}h${n(w + 4 - 2 * r)}q${r} 0 ${r} ${r}v${n(h - 2 * r)}q0 ${r} ${-r} ${r}h${n(-(w + 4 - 2 * r))}q${-r} 0 ${-r} ${-r}v${n(-(h - 2 * r))}q0 ${-r} ${r} ${-r}z`;
    })
    .join("");
