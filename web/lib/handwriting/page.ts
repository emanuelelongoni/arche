// Handwriting as pictures for a model: black on white, with the number of each row in the margin.
import { boundsOf, outline } from "../study/ink";
import type { Hand, Pt } from "../study/store";

const MARGIN = 56;
const TALL = 1000;
/** The largest picture that is not made smaller before it is read: its longer side, and its squares of 28 pixels. */
export const EDGE = 2576;
export const SQUARES = 4784;
export const fits = (w: number, h: number) => Math.max(w, h) <= EDGE && Math.ceil(w / 28) * Math.ceil(h / 28) <= SQUARES;

/** PNGs in base64, cut between rows where the paper is long. */
export function picturesOf(hand: Hand, rows: Pt[][][]): string[] {
  const boxes = rows.map((strokes, i) => ({ n: i + 1, strokes, ...boundsOf(strokes.map((pts) => ({ pts })))! }));
  const pages: (typeof boxes)[] = [];
  for (const b of boxes) {
    const page = pages.at(-1);
    if (page && b.y + b.h - Math.min(...page.map((o) => o.y)) <= TALL) page.push(b);
    else pages.push([b]);
  }
  return pages.map((page) => {
    const top = Math.min(...page.map((b) => b.y)) - 16;
    const [w, h] = [hand.width + MARGIN, Math.max(...page.map((b) => b.y + b.h)) + 16 - top];
    let k = 2;
    while (!fits(Math.ceil(w * k), Math.ceil(h * k))) k *= 0.95;
    const canvas = document.createElement("canvas");
    canvas.width = Math.ceil(w * k);
    canvas.height = Math.ceil(h * k);
    const c = canvas.getContext("2d")!;
    c.fillStyle = "#fff";
    c.fillRect(0, 0, canvas.width, canvas.height);
    c.scale(k, k);
    c.translate(MARGIN, -top);
    c.fillStyle = c.strokeStyle = "#1560bd";
    c.font = "15px sans-serif";
    c.textAlign = "right";
    c.textBaseline = "middle";
    for (const b of page) {
      c.fillText(String(b.n), -16, b.y + b.h / 2);
      c.fillRect(-11, b.y - 2, 2, b.h + 4);
    }
    c.fillStyle = "#000";
    for (const s of page.flatMap((b) => b.strokes)) c.fill(new Path2D(outline(s, 3.4)));
    return canvas.toDataURL("image/png").split(",")[1];
  });
}
