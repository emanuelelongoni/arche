"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../top-limits/opens.css";

const [W, H] = [640, 330];
const X = (x: number) => 60 + x * 130;
const Y = (v: number) => 270 - v * 60;
const KEEP = ["both pieces", "the left one", "the right one", "neither"];

/** Two curves, on the left and on the right of a cut, and who keeps the point of the cut. */
export default function OwnJoint() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, put] = useState([1, 3, 2, 3, 1, 2]);
  const [keep, give] = useState(0);
  const meet = at[2] === at[3];
  const set = (i: number, v: number) => put(at.map((w, j) => (j === i ? clamp(Math.round(v * 4) / 4, 0, 4) : w)));
  const place = (i: number) => (i < 3 ? i : i - 1);
  const has = [keep === 0 || keep === 1, keep === 0 || keep === 2];
  const line = (from: number) => [0, 1, 2].map((i) => `${X(place(from + i))} ${Y(at[from + i])}`).join("L");
  return (
    <>
      <p>The line is cut at 2. On each piece you have a continuous function. Pull its points. The point 2 itself is kept by</p>
      <Choose names={KEEP} at={keep} on={give} label="Who keeps the point 2" />
      <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="Two curves that come to the cut from both sides">
        <path className="axis" d={`M0 270H${W}`} />
        <path className="strip__edge" d={`M${X(2)} 20V282`} />
        <path className="graph" d={`M0 ${Y(at[0])}L${line(0)}`} />
        <path className="graph" d={`M${line(3)}L${W} ${Y(at[5])}`} />
        {at.map((v, i) => (
          <Grip key={i} svg={svg} x={X(place(i))} y={Y(v)} now={v} min={0} max={4} kind={i === 2 || i === 3 ? (has[i - 2] ? "a" : "b") : "a"} label={i === 2 ? "Where the left curve comes to 2" : i === 3 ? "Where the right curve comes to 2" : `The value at ${place(i)}`} move={(_, py) => set(i, (270 - py) / 60)} nudge={(d) => set(i, v + d / 4)} />
        ))}
        {[0, 1, 2, 3, 4].map((x) => (
          <text key={x} x={X(x)} y={314}>
            {x}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {keep === 0 ? (meet ? "Together they are one continuous function." : "Together they are no function at all.") : keep === 3 ? "A continuous function, but not on the whole line." : meet ? "Continuous, but not because of the theorem." : "Each piece is continuous, and the whole jumps."}
        </p>
        <p>
          {keep === 0
            ? meet
              ? `Both pieces are closed, and at 2 both say ${dec(at[2])}. That is all the theorem asks. Nobody has to look at the curve near 2.`
              : `At 2 one piece says ${dec(at[2])} and the other ${dec(at[3])}. The condition that they agree where they overlap is broken.`
            : keep === 3
              ? `Both pieces are open in what is left of the line. ${meet ? `At 2 one can put in the value ${dec(at[2])}, and only this one, so that the function stays continuous.` : "And no value at 2 makes a continuous function on the whole line."}`
              : meet
                ? `The pieces do not overlap, and one of them is not closed. So the theorem is silent. Here it goes well only because you have brought both curves to the height ${dec(at[2])}.`
                : `The pieces share no point, so nothing has asked the two heights ${dec(at[2])} and ${dec(at[3])} to agree. One of the pieces is not closed, and the theorem is silent.`}
        </p>
      </div>
    </>
  );
}
