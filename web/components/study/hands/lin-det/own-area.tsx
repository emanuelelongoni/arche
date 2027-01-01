"use client";

import { useRef, useState } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Arrow, CX, CY, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { area, isZero, plus, rectangle, slide } from "./areas";
import { Slab, Within, say } from "./parts";

/** The reader's own sides: v, and two vectors for the other side. */
const own = kept<{ v: P2; w: P2; u: P2 }>({ v: [3, 1], w: [1, 2], u: [1, -2] });
const SUMS: { name: string; v: P2; w: P2; u: P2 }[] = [
  { name: "two on different sides", v: [3, 1], w: [1, 2], u: [1, -2] },
  { name: "two on one side", v: [3, 0], w: [1, 1], u: [-1, 2] },
  { name: "the two squares", v: [1, 0], w: [0, 1], u: [0, -1] },
  { name: "one along v", v: [2, 1], w: [-1, 2], u: [2, 1] },
];
const PAIRS: { name: string; v: P2; w: P2 }[] = [
  { name: "the example", v: [3, 1], w: [1, 2] },
  { name: "the sides exchanged", v: [1, 2], w: [3, 1] },
  { name: "v upright", v: [0, 2], w: [3, 1] },
  { name: "on one line", v: [1, 1], w: [3, 3] },
];
const D = ({ of }: { of: string }) => (
  <>
    <i>D</i>(<i>v</i>, <i>{of}</i>)
  </>
);

function Sum() {
  const svg = useRef<SVGSVGElement>(null);
  const { v, w, u } = own.use();
  const S = 34;
  const both = plus(w, u);
  const [p, q] = [area(v, w), area(v, u)];
  const [P, Q, R] = [p, q, p + q].map(Math.abs);
  const same = (g: (typeof SUMS)[number]) => [g.v, g.w, g.u].join() === [v, w, u].join();
  return (
    <>
      <p>
        Pull the tips of <i>v</i>, <i>w</i> and <i>w</i>′. Or begin with
      </p>
      <Choose names={SUMS.map((g) => g.name)} at={SUMS.findIndex(same)} on={(i) => own.set({ v: SUMS[i].v, w: SUMS[i].w, u: SUMS[i].u })} label="Vectors to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`Parallelograms over v with the areas ${P} and ${Q}, and with the sum of the two sides ${R}`}>
          <Within>
            <Slab v={v} w={w} s={S} kind="a" />
            <Slab v={v} w={u} s={S} kind="b" />
            <Slab v={v} w={both} s={S} kind="c" />
          </Within>
          <Arrow v={v} s={S} kind="c" />
          <Arrow v={w} s={S} kind="a" />
          <Arrow v={u} s={S} kind="b" />
          <Name v={v} s={S}>
            v
          </Name>
          <Name v={w} s={S}>
            w
          </Name>
          <Name v={u} s={S}>
            w′
          </Name>
          <Tip svg={svg} v={v} s={S} kind="a" name="The vector v" most={3} on={(v) => own.set({ v })} />
          <Tip svg={svg} v={w} s={S} kind="a" name="The vector w" most={3} on={(w) => own.set({ w })} />
          <Tip svg={svg} v={u} s={S} kind="b" name="The vector w′" most={3} on={(u) => own.set({ u })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{P + Q === R ? `The sizes add up: ${P} + ${Q} = ${R}.` : `The sizes do not add up: ${P} + ${Q} is not ${R}.`}</p>
          <p>
            {say(isZero(v)
              ? "With *v* = 0 there is no parallelogram at all."
              : p * q < 0
                ? "The vectors *w* and *w*′ lie on different sides of the line of *v*. Their heights work against each other."
                : p * q > 0
                  ? "The vectors *w* and *w*′ lie on the same side of the line of *v*."
                  : `${!p && !q ? "Both lie" : p ? "The vector *w*′ lies" : "The vector *w* lies"} on the line of *v*, and ${!p && !q ? "both parallelograms are" : "its parallelogram is"} flat.`)}
          </p>
          <p>
            With a sign, <D of="w" /> = {signed(p)} and <D of="w′" /> = {signed(q)}. The broken parallelogram over <i>w</i> + <i>w</i>′ has {signed(p + q)}, the sum.
          </p>
        </div>
      </div>
    </>
  );
}

/** The two sides, slid by hand. It begins anew when other sides are chosen. */
function Slides({ v: v0, w: w0 }: { v: P2; w: P2 }) {
  const svg = useRef<SVGSVGElement>(null);
  const S = 44;
  const [{ v, w }, set] = useState({ v: v0, w: w0 });
  const all = area(v0, w0);
  const form = rectangle(v, w);
  const moved = v !== v0 || w !== w0;
  const grip = (one: "v" | "w") => {
    const [x, along] = one === "v" ? [v, w] : [w, v];
    const go = (to: P2, snap: number) => {
      const next = slide(x, along, to, snap, 4.7);
      if (next !== x) set(one === "v" ? { v: next, w } : { v, w: next });
    };
    const l = Math.hypot(...along) || 1;
    return {
      x: CX + x[0] * S,
      y: CY - x[1] * S,
      now: Math.round(x[0] * 100) / 100,
      says: `${dec(x[0])} and ${dec(x[1])}`,
      move: (px: number, py: number) => go([(px - CX) / S, (CY - py) / S], 0.14),
      // To the left and down go against the direction of the other side. A step ends where the vector is upright or flat.
      nudge: (d: number) => go(plus(x, along, (d * 0.25) / l), 0.13),
    };
  };
  const track = (at: P2, along: P2) => {
    const l = Math.hypot(...along);
    return l < 1e-9 ? null : <path className="guide" d={`M${CX + (at[0] - (along[0] / l) * 14) * S} ${CY - (at[1] - (along[1] / l) * 14) * S}L${CX + (at[0] + (along[0] / l) * 14) * S} ${CY - (at[1] + (along[1] / l) * 14) * S}`} />;
  };
  const I = ({ children }: { children: string }) => <i>{children}</i>;
  return (
    <div className="duo">
      <Sheet svg={svg} s={S} label={`A parallelogram with the sides (${v.map((x) => dec(x)).join(", ")}) and (${w.map((x) => dec(x)).join(", ")})`}>
        <Within>
          {track(v, w)}
          {track(w, v)}
          {moved && <Slab v={v0} w={w0} s={S} kind="c" />}
          <Slab v={v} w={w} s={S} kind={all < 0 ? "b" : "a"} />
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
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">{all ? `However you slide, the area stays ${signed(all)}.` : "The area is 0, and it stays 0."}</p>
        <p>
          {!all ? (
            isZero(v) || isZero(w) ? (
              <>One side has become 0. This happens only if the two sides lie on one line.</>
            ) : (
              <>The two sides lie on one line. Pull one of them until it is 0.</>
            )
          ) : form === "flat" ? (
            <>
              A rectangle: {dec(v[0])} · {w[1] < 0 ? `(${dec(w[1])})` : dec(w[1])} = {signed(all)}. {all < 0 ? "One of the two sides is turned round, and gives the sign." : v[0] < 0 ? "Both sides are turned round, and the two signs cancel." : "Nothing is turned round."}
            </>
          ) : form === "upright" ? (
            <>
              A rectangle, but with <I>v</I> upright and <I>w</I> flat. Its size is {dec(Math.abs(v[1] * w[0]))}. The sides stand in the other order, and this costs one sign{v[1] * w[0] < 0 ? "; a side that is turned round costs another one" : ""}: {signed(all)}.
            </>
          ) : v[0] === 0 || w[0] === 0 ? (
            <>One side is upright. Now pull the other one until it lies flat.</>
          ) : v[1] === 0 || w[1] === 0 ? (
            <>One side lies flat. Now pull the other one until it is upright.</>
          ) : (
            <>Each side slides along the dotted line, in the direction of the other. Can you make a rectangle?</>
          )}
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
function Pulled() {
  const { v, w } = own.use();
  return (
    <>
      <p>
        {PAIRS[0].v.join() === v.join() && PAIRS[0].w.join() === w.join() ? "The two sides of the example." : <>These are your <i>v</i> and <i>w</i>.</>} Pull the tips, or take
      </p>
      <Choose names={PAIRS.map((g) => g.name)} at={PAIRS.findIndex((g) => [g.v, g.w].join() === [v, w].join())} on={(i) => own.set({ v: PAIRS[i].v, w: PAIRS[i].w })} label="Sides to begin with" />
      <Slides key={[v, w].join()} v={v} w={w} />
    </>
  );
}

/** The reader's own parallelograms: areas that are added (`add`), and sides that slide until a rectangle is left (`slide`). */
export default function OwnArea({ show = "add" }: { show?: "add" | "slide" }) {
  return show === "add" ? <Sum /> : <Pulled />;
}
