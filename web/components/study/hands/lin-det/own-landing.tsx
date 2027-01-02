"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { dec } from "../numbers";
import { Arrow, CX, CY, Name, Sheet, type P2 } from "../lin-shared/sheet";
import { area, isZero, plus, slide } from "./areas";
import { Slab, Within } from "./parts";

const PAIRS: { name: string; v: P2; w: P2 }[] = [
  { name: "(3, 1) and (1, 2)", v: [3, 1], w: [1, 2] },
  { name: "the other order", v: [1, 2], w: [3, 1] },
  { name: "(−2, 1) and (1, 1)", v: [-2, 1], w: [1, 1] },
  { name: "(0, 2) and (−1, 1)", v: [0, 2], w: [-1, 1] },
  { name: "on one line", v: [1, 1], w: [3, 3] },
];
const S = 38;
const FAR = 5.4;
/** At most two decimals, and none that are not needed. */
const num = (x: number) => dec(x).replace(/\.?0+$/, "");
const point = (v: P2) => `(${num(v[0])}, ${num(v[1])})`;

function Slides({ v: v0, w: w0 }: { v: P2; w: P2 }) {
  const svg = useRef<SVGSVGElement>(null);
  const [{ v, w }, set] = useState({ v: v0, w: w0 });
  const all = area(v0, w0);
  const moved = v !== v0 || w !== w0;
  const there = v[0] === 1 && v[1] === 0;
  const box = there && w[0] === 0;
  const grip = (one: "v" | "w") => {
    const [x, along, goal]: [P2, P2, P2] = one === "v" ? [v, w, [1, 0]] : [w, v, [0, 0]];
    const go = (to: P2, snap: number) => {
      const next = slide(x, along, to, snap, FAR, goal);
      if (next !== x) set(one === "v" ? { v: next, w } : { v, w: next });
    };
    const l = Math.hypot(...along) || 1;
    return {
      x: CX + x[0] * S,
      y: CY - x[1] * S,
      now: Math.round(x[0] * 100) / 100,
      min: -FAR,
      max: FAR,
      says: `${num(x[0])} and ${num(x[1])}`,
      move: (px: number, py: number) => go([(px - CX) / S, (CY - py) / S], 0.16),
      // To the left and down go against the direction of the other side.
      nudge: (d: number) => go(plus(x, along, (d * 0.25) / l), 0.13),
    };
  };
  const track = (at: P2, along: P2) => {
    const l = Math.hypot(...along);
    return l < 1e-9 ? null : <path className="guide" d={`M${CX + (at[0] - (along[0] / l) * 16) * S} ${CY - (at[1] - (along[1] / l) * 16) * S}L${CX + (at[0] + (along[0] / l) * 16) * S} ${CY - (at[1] + (along[1] / l) * 16) * S}`} />;
  };
  return (
    <div className="duo">
      <Sheet svg={svg} s={S} label={`A parallelogram with the sides v = ${point(v)} and w = ${point(w)}`}>
        <Within>
          {track(v, w)}
          {track(w, v)}
          {moved && <Slab v={v0} w={w0} s={S} kind="c" />}
          <Slab v={v} w={w} s={S} kind={all < 0 ? "b" : "a"} />
          <circle className="goal" cx={CX + S} cy={CY} r={14} />
        </Within>
        <Arrow v={v} s={S} kind="a" />
        <Arrow v={w} s={S} kind="b" />
        <Name v={v} s={S}>
          v
        </Name>
        <Name v={w} s={S}>
          w
        </Name>
        <Grip svg={svg} kind="a" label="Slide v along w" {...grip("v")} />
        <Grip svg={svg} kind="b" label="Slide w along v" {...grip("w")} />
      </Sheet>
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p className="big">
          {box && all ? `The box ends ${Math.abs(all)} ${all > 0 ? "above" : "below"} the line.` : isZero(v) || isZero(w) ? "One side has become 0. There is no box." : there ? "The base is there. Now make the other side upright." : !all ? "Is there a box for these two sides?" : "Slide the tip of v into the ring, and make w upright."}
        </p>
        <p>
          <i>v</i> = {point(v)}, <i>w</i> = {point(w)}
        </p>
        <p>
          {!all
            ? isZero(v) || isZero(w)
              ? "This happens only if both sides lie on one line."
              : "Both sides lie on one line. Pull one of them until it is 0."
            : box
              ? "Slide on, and come back to the ring by another way. Can the box end somewhere else?"
              : "Each side slides along its dotted line, in the direction of the other one."}
        </p>
        {moved && (
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => set({ v: v0, w: w0 })}>
              Slide back
            </button>
          </p>
        )}
      </div>
    </div>
  );
}

/** Two sides that slide along each other until a box on the base (1, 0) is left, above the line or below it. */
export default function OwnLanding() {
  const [at, pick] = useState(0);
  return (
    <>
      <p>
        The sides <i>v</i> and <i>w</i> are
      </p>
      <Choose names={PAIRS.map((g) => g.name)} at={at} on={pick} label="Sides to begin with" />
      <Slides key={at} v={PAIRS[at].v} w={PAIRS[at].w} />
    </>
  );
}
