"use client";

import Link from "next/link";
import { useEffect, useRef, useState, type CSSProperties, type KeyboardEvent, type MouseEvent } from "react";
import type { Sign } from "../../lib/faces/data";
import { onWidth, useData } from "./parts";
import "./signs.css";

interface Ink {
  left: number;
  top: number;
  width: number;
  height: number;
}
interface Box {
  x: number;
  y: number;
  w: number;
  h: number;
}
/** A letter is stretched at most so many times as far one way as the other, and further in the narrow boxes beside an open one. */
const STRETCH = 2.3;
const FURTHER = 4;
/** The sign that is open at first, and its place: near the top on every screen. */
const FIRST = "∞";
const PLACE = 7;
/** The bar at the top of the page, which lies over what is scrolled. */
const BAR_OF_PAGE = 72;
/** Without the bar above what follows, a root looks like a tick. */
const ROOT = "√";
const BAR = 55;

const mixed = (s: string) => [...s].reduce((h, c) => Math.imul(h ^ c.codePointAt(0)!, 16777619) >>> 0, 2166136261);
/** Like a printer's case, it has no order that one could read off. */
function shuffled(all: Sign[]) {
  const out = [...all].sort((a, b) => mixed(a.name + a.sign) - mixed(b.name + b.sign));
  const first = out.findIndex((s) => s.sign === FIRST);
  if (first >= 0) out.splice(PLACE, 0, ...out.splice(first, 1));
  return out;
}
/** Twice as many entries make a box larger by the same amount, whatever the sign. */
const weight = (s: Sign) => 1.5 + Math.log2(s.many);
const sum = (of: number[]) => of.reduce((a, b) => a + b, 0);

/** Where the ink of a sign lies, in a font of 100 pixels. */
function inkOf({ sign, font }: Sign, pen: CanvasRenderingContext2D): Ink {
  pen.font = fontOf(font, 100);
  const m = pen.measureText(sign);
  return { left: -m.actualBoundingBoxLeft, top: -m.actualBoundingBoxAscent, width: m.actualBoundingBoxLeft + m.actualBoundingBoxRight + (sign === ROOT ? BAR : 0), height: m.actualBoundingBoxAscent + m.actualBoundingBoxDescent };
}
const fontOf = (font: Sign["font"], size: number) => `${font === "Math" ? "italic " : ""}${size}px KaTeX_${font}`;

/** Rows of boxes that fill the sheet. The open one takes what it needs, and all the others make room: the sheet stays as large as it is. */
function lay(signs: Sign[], open: number | null, room: number, phone: boolean): { boxes: Box[]; height: number; per: number } {
  const per = phone ? 5 : Math.min(14, Math.max(6, Math.round(room / 118)));
  const rows: number[][] = [];
  signs.forEach((_, i) => (rows[Math.floor(i / per)] ??= []).push(i));
  // No row of one or two: the last ones go to the rows before them.
  if (rows.length > 1 && rows.at(-1)!.length < per / 2) for (const [k, i] of rows.pop()!.entries()) rows[rows.length - 1 - (k % rows.length)].push(i);
  const tall = phone ? (room < 360 ? 430 : 384) : room < 1000 ? 430 : 372;
  // However few the rows are, those beside an open one keep a height that one can press.
  const height = Math.round(Math.max(rows.length * (phone ? 78 : Math.max(124, (room / per) * 1.08)), tall + (rows.length - 1) * 64));
  const heavy = rows.map((r) => (sum(r.map((i) => weight(signs[i]))) / r.length) ** 1.6);
  const at = open === null ? -1 : rows.findIndex((r) => r.includes(open));
  const rest = sum(heavy) - (at < 0 ? 0 : heavy[at]);
  const boxes: Box[] = [];
  let y = 0;
  rows.forEach((r, k) => {
    const h = k === at ? tall : ((height - (at < 0 ? 0 : tall)) * heavy[k]) / rest;
    const wide = k === at ? Math.min(room - (phone ? 27 : 44) * (r.length - 1), phone ? room : 690) : 0;
    const others = sum(r.filter((i) => i !== open).map((i) => weight(signs[i])));
    const least = k === at && phone ? 27 : k === at ? 44 : 0;
    const free = room - wide - least * (k === at ? r.length - 1 : 0);
    let x = 0;
    for (const i of r) {
      const w = i === open ? wide : least + (free * weight(signs[i])) / others;
      // Whole pixels, so that the lines between the boxes are sharp.
      const [left, top] = [Math.round(x), Math.round(y)];
      boxes[i] = { x: left, y: top, w: Math.round(x + w) - left, h: Math.round(y + h) - top };
      x += w;
    }
    y += h;
  });
  return { boxes, height, per };
}
/** As large as the room allows, and stretched no more than a letter bears. */
function fit(ink: Ink, w: number, h: number, most: number) {
  const [x, y] = [w / ink.width, h / ink.height];
  return { w: ink.width * Math.min(x, y * most), h: ink.height * Math.min(y, x * most) };
}

/** A printer's case with the signs of mathematics, each box roughly the larger the more entries use the sign. One that is pressed opens, and shows entries that are written with it. */
export default function Signs() {
  const got = useData<Sign[]>("signs");
  const sheet = useRef<HTMLDivElement>(null);
  const [signs, set] = useState<{ all: Sign[]; inks: Ink[] } | null>(null);
  const [room, measure] = useState(0);
  const [open, turn] = useState<number | null>(null);
  /** The one that the Tab key comes to. */
  const [here, go] = useState(0);

  useEffect(() => {
    if (!got?.length) return;
    let on = true;
    const all = shuffled(got);
    const first = Math.max(0, all.findIndex((s) => s.sign === FIRST));
    // The letters are measured, so they have to be here first. If a font does not come, the sheet does without it.
    void Promise.allSettled([...new Set(all.map((s) => s.font))].map((f) => document.fonts.load(fontOf(f, 100), all.filter((s) => s.font === f).map((s) => s.sign).join("")))).then(() => {
      if (!on) return;
      const pen = document.createElement("canvas").getContext("2d")!;
      set({ all, inks: all.map((s) => inkOf(s, pen)) });
      turn(first);
      go(first);
    });
    return () => void (on = false);
  }, [got]);
  useEffect(() => {
    if (!signs) return;
    const of = sheet.current!;
    const look = () => measure(of.clientWidth);
    look();
    return onWidth(of, look);
  }, [signs]);

  if (!signs) return null;
  const { all, inks } = signs;
  const phone = room < 700;
  const { boxes, height } = room ? lay(all, open, room, phone) : { boxes: [], height: 0 };
  const press = (e: MouseEvent, i: number) => {
    // The second press of a double one would close it again.
    if (e.detail > 1) return;
    go(i);
    turn(open === i ? null : i);
    if (open === i) return;
    // Where the box comes to lie, the page follows it: its sign stays below the bar of the page, and as much of the rest as has room is above the edge of the screen.
    const box = lay(all, i, room, phone).boxes[i];
    const top = sheet.current!.getBoundingClientRect().top + box.y;
    const by = Math.min(Math.max(0, top + box.h + 8 - innerHeight), top - BAR_OF_PAGE);
    if (by) scrollBy({ top: by, behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "instant" : "smooth" });
  };
  /** The arrows go from box to box as one sees them. */
  const key = (e: KeyboardEvent, i: number) => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    if (e.key === "Escape" && open !== null) {
      (sheet.current!.children[open].firstElementChild as HTMLElement).focus({ preventScroll: true });
      return turn(null);
    }
    const along = { ArrowRight: 1, ArrowLeft: -1 }[e.key];
    const down = { ArrowDown: 1, ArrowUp: -1 }[e.key];
    if (!along && !down) return;
    let to = i + (along ?? 0);
    if (down) {
      const me = boxes[i];
      const middle = me.x + me.w / 2;
      const line = down > 0 ? me.y + me.h + 1 : me.y - 1;
      to = boxes.findIndex((b) => b.y <= line && b.y + b.h > line && b.x <= middle && b.x + b.w > middle);
    }
    if (!all[to]) return;
    e.preventDefault();
    go(to);
    (sheet.current!.children[to].firstElementChild as HTMLElement).focus();
  };
  return (
    <div ref={sheet} className="signs" role="group" aria-label="Signs of mathematics" style={{ height }}>
      {boxes.map((b, i) => {
        const s = all[i];
        const on = i === open;
        // The open one shows its sign on the left, on a phone above, and its entries in the rest.
        const [w, h] = on ? (phone ? [b.w, 126] : [b.w * 0.34, b.h]) : [b.w, b.h];
        const pad = Math.min(on ? 26 : 15, w * 0.16, h * 0.18);
        const ink = inks[i];
        const size = fit(ink, w - 2 * pad, h - 2 * pad, !on && open !== null && b.y === boxes[open].y ? FURTHER : STRETCH);
        return (
          <div key={s.sign + s.font} className={on ? "is-open" : undefined} style={{ left: b.x, top: b.y, width: b.w, height: b.h }}>
            <button type="button" aria-expanded={on} aria-label={s.name} tabIndex={i === here ? 0 : -1} style={{ width: w, height: h }} onClick={(e) => press(e, i)} onKeyDown={(e) => key(e, i)}>
              <svg aria-hidden="true" viewBox={`${ink.left} ${ink.top} ${ink.width} ${ink.height}`} preserveAspectRatio="none" style={{ width: size.w, height: size.h }}>
                <text style={{ font: fontOf(s.font, 100) } as CSSProperties}>{s.sign}</text>
                {s.sign === ROOT && <rect x={ink.left + ink.width - BAR - 1} y={ink.top} width={BAR + 1} height={4} />}
              </svg>
            </button>
            {on && (
              <ul style={{ left: phone ? 0 : w, top: phone ? h : 0, width: phone ? b.w : b.w - w }}>
                {s.of.map(([id, title]) => (
                  <li key={id}>
                    <Link href={`/atom/${id}`} prefetch={false} onClick={(e) => e.detail > 1 && e.preventDefault()} onKeyDown={(e) => e.key === "Escape" && key(e, i)}>
                      {title}
                    </Link>
                  </li>
                ))}
              </ul>
            )}
          </div>
        );
      })}
    </div>
  );
}
