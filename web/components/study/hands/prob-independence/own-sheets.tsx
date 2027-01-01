"use client";

import { useRef, useState, type PointerEvent } from "react";
import { Choose, place } from "../kit";
import { agree, EMPTY, HEART, LAMP, second, TALL, tosses, WIDE } from "./sheets";
import "../prob-chance/chance.css";
import "./independence.css";

const PICTURES = [
  { name: "a lamp", cells: LAMP },
  { name: "a heart", cells: HEART },
  { name: "nothing yet", cells: EMPTY },
];
const squares = (on: boolean[]) => on.map((v, i) => (v ? `M${i % WIDE} ${Math.floor(i / WIDE)}h1v1h-1z` : "")).join("");
const Sheet = ({ on, name }: { on: boolean[]; name: string }) => (
  <figure>
    <svg viewBox={`0 0 ${WIDE} ${TALL}`} className="art" role="img" aria-label={`${name}: squares without any order`}>
      <rect className="pi-paper" width={WIDE} height={TALL} />
      <path className="pc-heap" d={squares(on)} />
    </svg>
    <figcaption>{name}</figcaption>
  </figure>
);

/** Two sheets that look like tosses of fair coins and agree exactly where the reader's picture is light. Drawing changes the second sheet only, and it stays noise. */
export default function OwnSheets() {
  const [picture, draw] = useState(LAMP);
  const [seed, toss] = useState(1);
  const [at, go] = useState(-1);
  const brush = useRef<boolean | null>(null);
  const one = tosses(seed);
  const two = second(one, picture);
  const put = (i: number, v: boolean) => draw((p) => (p[i] === v ? p : p.map((c, j) => (j === i ? v : c))));
  const cell = (e: PointerEvent<SVGSVGElement>) => {
    const p = place(e.currentTarget, e);
    const [x, y] = [Math.floor(p.x), Math.floor(p.y)];
    return x >= 0 && y >= 0 && x < WIDE && y < TALL ? y * WIDE + x : -1;
  };
  return (
    <>
      <Choose names={PICTURES.map((p) => p.name)} at={PICTURES.findIndex((p) => p.cells === picture)} on={(i) => draw(PICTURES[i].cells)} label="The picture to hide" />
      <div className="pi-sheets">
        <Sheet on={one} name="the first friend’s sheet" />
        <Sheet on={two} name="the second friend’s sheet" />
        <figure>
          <svg
            viewBox={`0 0 ${WIDE} ${TALL}`}
            className="art pi-draw"
            role="group"
            tabIndex={0}
            aria-label="Where the two sheets agree. Draw here with the mouse, by tapping, or with the arrow keys and the space bar."
            onPointerDown={(e) => {
              const i = cell(e);
              if (e.pointerType !== "mouse" || i < 0) return;
              brush.current = !picture[i];
              e.currentTarget.setPointerCapture(e.pointerId);
              put(i, brush.current);
            }}
            onPointerMove={(e) => {
              const i = cell(e);
              if (brush.current !== null && i >= 0) put(i, brush.current);
            }}
            onPointerUp={(e) => {
              const i = cell(e);
              if (e.pointerType !== "mouse" && i >= 0) put(i, !picture[i]);
              brush.current = null;
            }}
            onPointerCancel={() => (brush.current = null)}
            onBlur={() => go(-1)}
            onKeyDown={(e) => {
              const now = at < 0 ? WIDE * 8 + 8 : at;
              const [x, y] = [now % WIDE, Math.floor(now / WIDE)];
              const to: Record<string, number> = { ArrowLeft: x ? now - 1 : now, ArrowRight: x < WIDE - 1 ? now + 1 : now, ArrowUp: y ? now - WIDE : now, ArrowDown: y < TALL - 1 ? now + WIDE : now };
              if (!(e.key in to) && e.key !== " ") return;
              e.preventDefault();
              go(to[e.key] ?? now);
              if (e.key === " ") put(now, !picture[now]);
            }}
          >
            <rect className="pi-paper" width={WIDE} height={TALL} />
            <path className="pi-lit" d={squares(agree(one, two))} />
            {at >= 0 && <rect className="pi-here" x={at % WIDE} y={Math.floor(at / WIDE)} width={1} height={1} />}
          </svg>
          <figcaption>where the two agree: draw here</figcaption>
        </figure>
      </div>
      <div className="pc-trust">
        <button type="button" onClick={() => toss(seed + 1)}>show other tosses</button>
      </div>
    </>
  );
}
