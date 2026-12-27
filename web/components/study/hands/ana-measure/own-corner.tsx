"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { without } from "./corner";
import "./own-corner.css";

const S = 360;
const GIVEN = [
  { name: "a square", a: 0.3, b: 0.3 },
  { name: "low and wide", a: 0.6, b: 0.1 },
  { name: "high and narrow", a: 0.1, b: 0.6 },
];
const keep = (v: number) => clamp(Math.round(v * 100) / 100, 0.01, 1);

/** The reader cuts a rectangle out of the bad corner. What is left has a volume, and it depends on the shape of the rectangle only. */
export default function OwnCorner() {
  const [{ a, b }, set] = useState({ a: 0.4, b: 0.2 });
  const [was, setWas] = useState<number | null>(null); // the value before the rectangle was made smaller
  const svg = useRef<SVGSVGElement>(null);
  const v = without(a, b);
  const cut = (x: number, y: number) => {
    set({ a: keep(x), b: keep(y) });
    setWas(null);
  };
  const [x, y] = [20 + a * S, 380 - b * S];
  return (
    <>
      <p>Pull the point. It cuts a rectangle out of the bad corner. On the rest of the square nothing is infinite, and both orders give the same number.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => cut(GIVEN[i].a, GIVEN[i].b)} label="A rectangle to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 420" className="art art--square" role="group" aria-label={`The square without a rectangle of width ${dec(a)} and height ${dec(b)}`}>
          <path className="up" d={`M20 380H380V20Z`} />
          <path className="down" d={`M20 380V20H380Z`} />
          <rect className="cutout" x={20} y={y} width={a * S} height={b * S} />
          <text x={296} y={272}>
            above the ground
          </text>
          <text x={110} y={150}>
            below it
          </text>
          <text x={380} y={408}>
            x
          </text>
          <text x={6} y={30}>
            y
          </text>
          <Grip svg={svg} x={x} y={y} now={Number(v.toFixed(2))} says={`width ${dec(a)}, height ${dec(b)}`} kind="a" label="The corner of the rectangle" move={(px, py) => cut((px - 20) / S, (380 - py) / S)} nudge={(d, upright) => (upright ? cut(a, b + d / 50) : cut(a + d / 50, b))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em", "--say-narrow": "20em" } as React.CSSProperties}>
          <p className="big">The rest has the volume {dec(v, 3)}.</p>
          <p>
            {was !== null
              ? `The rectangle is only half as wide and half as high as before, and the volume of the rest has not changed. It only knows how many times as wide as high your rectangle is.`
              : a === b
                ? "A square leaves as much above the ground as below it."
                : a > b
                  ? "You have cut more from the heap than from the hole."
                  : "You have cut more from the hole than from the heap."}
          </p>
          <p>
            It is {dec(Math.PI / 4, 3)} − arctan({dec(a / b, a / b < 0.1 ? 3 : 2)}). Let the rectangle shrink to nothing, always with the same shape, and this number stays. With another shape you get another number, as you like, between −{dec(Math.PI / 4, 3)} and {dec(Math.PI / 4, 3)}.
          </p>
          <p className="hands__acts">
            <button
              type="button"
              className="drill__link"
              disabled={a < 0.02 || b < 0.02}
              onClick={() => {
                setWas(v);
                set({ a: a / 2, b: b / 2 });
              }}
            >
              Halve the width and the height
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
