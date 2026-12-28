"use client";

import type { CSSProperties } from "react";
import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { climb, columns, dimension, heights, squares } from "./ridge";
import "./roofs.css";

const own = kept({ r: 0.5, m: 2, n: 3 });
const ONE = 392;
const FOOT = 452;
const X = (x: number) => +(14 + x * ONE).toFixed(1);
const Y = (y: number) => +(FOOT - y * ONE).toFixed(1);
const through = (h: number[]) => `M${h.map((v, i) => `${X(i / (h.length - 1))} ${Y(v)}`).join("L")}`;

/** A curve of roofs whose factor the reader chooses: crossed with strides, or covered with squares. */
export default function Roofs({ show = "strides" }: { show?: "strides" | "squares" }) {
  const { r, m, n } = own.use();
  const paper = show === "squares";
  const factor = <Scrub value={r} min={0.3} max={0.7} step={0.01} px={7} show={(v) => dec(v, 2)} label="r" on={(v) => own.set({ r: +v.toFixed(2) })} />;
  return (
    <>
      <p>
        The heights shrink by the factor <i>r</i> = {factor}.{" "}
        {paper ? (
          <>
            The squares have the side 1/2<sup><i>n</i></sup>, <i>n</i> = <Scrub value={n} min={0} max={9} label="n" on={(v) => own.set({ n: v })} />.
          </>
        ) : (
          <>
            Cross with 2<sup><i>m</i></sup> strides, <i>m</i> = <Scrub value={m} min={0} max={12} label="m" on={(v) => own.set({ m: v })} />.
          </>
        )}
      </p>
      <div className="duo duo--even">
        <svg viewBox="0 0 420 466" className="art art--square" role="img" aria-label={paper ? "The curve, and the squares that cover it" : "The curve, and the way with these strides"}>
          <path className="axis" d={`M${X(0)} ${FOOT}H${X(1)}`} />
          {paper && columns(r, n).map(([a, b], j) => <rect key={j} className="roof-need" x={X(j / 2 ** n)} y={Y((b + 1) / 2 ** n)} width={+(ONE / 2 ** n).toFixed(2)} height={+(((b - a + 1) * ONE) / 2 ** n).toFixed(2)} />)}
          <path className="roof-curve" d={through(heights(r, 11))} />
          {!paper && <path className="roof-way" d={through(heights(r, m))} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          {paper ? <Squares r={r} n={n} /> : <Strides r={r} m={m} />}
        </div>
      </div>
    </>
  );
}

function Strides({ r, m }: { r: number; m: number }) {
  const total = climb(r, m);
  const added = m ? total - climb(r, m - 1) : 0;
  return (
    <>
      <p className="big">Up and down: {dec(total, 3)}</p>
      <p>{m === 0 ? "One stride goes from end to end, and both ends have the height 0." : added < 1e-9 ? "The last halving of the strides has added nothing. This need not be the end." : `The last halving of the strides has added ${added < 0.001 ? "less than 0.001" : dec(added, 3)}.`}</p>
      <p>
        {r < 0.5
          ? `The changes of slope 1, 2r, (2r)², … add up to ${dec(1 / (1 - 2 * r), 2)}. No stride is steeper, so the total never passes this number.`
          : r === 0.5
            ? "Each halving changes all slopes by 1. The total grows slowly, but it has no bound."
            : `The next halving changes all slopes by ${dec((2 * r) ** m, 2)}, ${m ? "more than the last one did" : "and the later ones by more"}. The total has no bound.`}
      </p>
    </>
  );
}

function Squares({ r, n }: { r: number; n: number }) {
  const now = squares(r, n);
  return (
    <>
      <p className="big">
        {now} {now === 1 ? "square" : "squares"}
      </p>
      <p>
        {n > 0 && `${dec(now / squares(r, n - 1), 2)} times as many as with squares twice as large. `}A line would need about 2 times as many at each step, a full square 4 times.
      </p>
      <p>
        {r < 0.5
          ? "In the long run the factor is 2 on average here too: the dimension is 1, and the length is finite."
          : r === 0.5
            ? "In the long run the factor is 2 on average here too: the dimension is 1. And still the length is infinite."
            : `In the long run the factor is 4r = ${dec(4 * r, 2)} on average. The dimension is ${dec(dimension(r), 2)}, and the length is infinite.`}
      </p>
    </>
  );
}
