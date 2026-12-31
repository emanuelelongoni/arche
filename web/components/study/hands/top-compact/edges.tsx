"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { edge, enough, rest, start, type Edges as Kind } from "./tails";
import "./edges.css";

const GIVEN: { name: string; e: Kind }[] = [
  { name: "1/2, 1/4, 1/8, …", e: "halves" },
  { name: "1, 1/2, 1/3, …", e: "one over n" },
  { name: "1, 1/√2, 1/√3, …", e: "one over root n" },
];
const RADII = [1, 0.5, 0.4];
const [L, STEP, FLOOR, H, MOST] = [34, 18.6, 216, 180, 30];

/** The edges of a box as bars. Which of them may one drop, if all that is dropped has to be short together? */
export default function Edges() {
  const [at, choose] = useState(1);
  const [r, pick] = useState(1);
  const [N, setN] = useState(5);
  const svg = useRef<SVGSVGElement>(null);
  const { e } = GIVEN[at];
  const eps = RADII[r];
  const lost = rest(e, N);
  const need = enough(e, eps);
  const x = L + STEP * N;
  const move = (v: number) => setN(clamp(Math.round(v), 0, MOST));
  return (
    <>
      <p>Each bar is an edge. Pull the cut: the edges to its right are dropped. The dropped edges together may have less than half of ε. The other half is for the first coordinates. (Very short edges are drawn a little too high, so that one can see them.)</p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={choose} label="The edges" />
      <div>
        <Choose names={RADII.map((v) => `ε = ${v}`)} at={r} on={pick} label="The radius" />
      </div>
      <svg ref={svg} viewBox="0 0 640 262" className="art edges" role="group" aria-label="The first thirty edges">
        {Array.from({ length: MOST }, (_, i) => (
          <path key={i} className={i < N ? "bar" : "bar bar--off"} strokeWidth={11} d={`M${L + STEP * (i + 0.5)} ${FLOOR}V${FLOOR - Math.max(0.8, H * edge(e, i + 1))}`} />
        ))}
        <text x={L + STEP * (MOST + 0.9)} y={FLOOR - 4}>
          …
        </text>
        <path className="guide" d={`M${L - 8} ${FLOOR}H622`} />
        <path className="cut" d={`M${x} 18V${FLOOR + 18}`} />
        <Grip svg={svg} x={x} y={FLOOR + 18} now={N} min={0} max={MOST} says={`after ${N} edges`} kind="b" label="The cut" move={(p) => move((p - L) / STEP)} nudge={(d) => move(N + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        {need < 0 ? (
          <>
            <p className="big">What is dropped has no bound.</p>
            <p>Take the first {N === 1 ? "edge" : `${N} edges`} and zeros after that. This gives a point of length about {dec(start(e, N), 2)}. The length grows without end, and what lies to the right of the cut is as long as one likes. No cut will do.</p>
          </>
        ) : (
          <>
            <p className="big">{lost < eps / 2 ? `${N} coordinates are enough.` : "More is dropped than our half of ε."}</p>
            <p>
              {lost < 0.0005 ? "The dropped edges together have a positive length of less than 0.0005" : `Together the dropped edges have a length of about ${dec(lost, 3)}`}, and our half is ε/2 = {dec(eps / 2, 2)}.{lost < eps / 2 && N > need && ` ${need} would do as well.`} In the first coordinates finitely many points are enough.
            </p>
          </>
        )}
      </div>
    </>
  );
}
