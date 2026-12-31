"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { SETS, belongs } from "./nearest";
import "./witness.css";

const X = (x: number) => 70 + 500 * x;
const Y = 220;

/** Is there a function that is 0 on a set and not 0 at a point? The distance from the set tries to be one. */
export default function Witness() {
  const [set, choose] = useState(1);
  const [x, setX] = useState(0.2);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setX(clamp(Math.round(v * 100) / 100, 0, 1));
  const { far, dots, bars } = SETS[set];
  const v = far(x);
  const touched = v < 1e-9;
  const path = Array.from({ length: 1001 }, (_, i) => `${X(i / 1000).toFixed(1)} ${(Y - 400 * far(i / 1000)).toFixed(1)}`).join("L");
  return (
    <>
      <p>Choose a set A and pull the point x. The curve is one function that is 0 on all of A, the distance from A. Is it 0 at x too?</p>
      <Choose names={SETS.map((s) => s.name)} at={set} on={choose} label="The set A" />
      <svg ref={svg} viewBox="0 0 640 290" className="art witness" role="group" aria-label="A set, a point, and the distance from the set">
        <path className="guide" d={`M${X(0)} ${Y}H${X(1)}M${X(x)} ${Y}V30`} />
        <path className="far" d={`M${path}`} />
        {bars.map(([a, b]) => (
          <g key={a}>
            <path className="of" d={`M${X(a)} ${Y}H${X(b)}`} />
            <circle className="open" cx={X(a)} cy={Y} r="5" />
            <circle className="open" cx={X(b)} cy={Y} r="5" />
          </g>
        ))}
        {dots.map((d) => (
          <circle key={d} className="point" cx={X(d)} cy={Y} r={d > 0.1 ? 5 : 2.5} />
        ))}
        <circle className="height" cx={X(x)} cy={Y - 400 * v} r="6" />
        <text x={X(0)} y={Y + 58} textAnchor="middle">
          0
        </text>
        <text x={X(1)} y={Y + 58} textAnchor="middle">
          1
        </text>
        <Grip svg={svg} x={X(x)} y={Y + 26} now={Math.round(x * 100)} min={0} max={100} says={dec(x)} kind="b" label="The point x" move={(u) => move((u - 70) / 500)} nudge={(d) => move(x + d * 0.01)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">{touched ? "Every continuous function that is 0 on A is 0 at x." : `This function is 0 on A and ${Math.abs(v * 1e4 - Math.round(v * 1e4)) < 1e-6 ? "" : "about "}${dec(v, 4)} at x.`}</p>
        <p>{touched ? (belongs(set, x) ? "The point x belongs to A." : "The point x is not in A, but A touches it. The ideal of A lies in the ideal of x.") : "So it lies in the ideal of A and not in the ideal of x. The set A does not touch x."}</p>
      </div>
    </>
  );
}
