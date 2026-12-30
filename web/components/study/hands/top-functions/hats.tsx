"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { depths, mean, shares } from "./depths";
import "./hats.css";

const X = (x: number) => 80 + 130 * (x + 0.5);
const [TOP, LOW] = [150, 320];
const XS = Array.from({ length: 401 }, (_, i) => -0.5 + i / 100);
const draw = (f: (x: number) => number, y: number, h: number, from = -0.5, to = 3.5) => `M${XS.filter((x) => x >= from - 1e-9 && x <= to + 1e-9).map((x) => `${X(x).toFixed(1)} ${(y - h * f(x)).toFixed(1)}`).join("L")}`;

/** Three open sets that cover the line, their weights, and an average of local choices. */
export default function Hats() {
  const [cut, setCut] = useState(0);
  const [x, setX] = useState(0.4);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setX(clamp(Math.round(v * 20) / 20, -0.5, 3.5));
  const w = shares(x, cut === 1);
  const a = depths(x);
  return (
    <>
      <p>Three open sets cover the line. Above are their weights. Below is the average of the three choices 0, 1/x and 0, one for each set. Pull the point. Then cut off the weights first and look again at 0.</p>
      <Choose names={["divide at once", "first cut off"]} at={cut} on={setCut} label="How the weights are made" />
      <svg ref={svg} viewBox="0 0 640 390" className="art hats" role="group" aria-label="Weights and an average">
        <path className="guide" d={`M60 ${TOP}H620M60 ${TOP - 110}H620M60 ${LOW}H620M${X(x)} 20V${LOW}`} />
        {[0, 1, 2].map((i) => (
          <path key={i} className={`hat h${i}`} d={draw((t) => shares(t, cut === 1)[i], TOP, 110)} />
        ))}
        <path className="mean" d={draw((t) => mean(t, cut === 1), LOW, 70, cut ? -0.5 : 0.01)} />
        {cut === 0 && (
          <>
            <path className="mean" d={`M${X(-0.5)} ${LOW}H${X(0)}`} />
            <circle className="gone" cx={X(0)} cy={LOW - 70} r="6" />
            <circle className="here" cx={X(0)} cy={LOW} r="6" />
          </>
        )}
        <text x={50} y={TOP - 104} textAnchor="end">
          1
        </text>
        <text x={50} y={LOW - 64} textAnchor="end">
          1
        </text>
        {[0, 1, 2, 3].map((n) => (
          <text key={n} x={X(n)} y={TOP + 24} textAnchor="middle">
            {n}
          </text>
        ))}
        <circle className="here" cx={X(x)} cy={LOW - 70 * mean(x, cut === 1)} r="5" />
        <Grip svg={svg} x={X(x)} y={360} now={Math.round(x * 20)} min={-10} max={70} says={dec(x)} kind="b" label="The point x" move={(u) => move((u - 80) / 130 - 0.5)} nudge={(d) => move(x + d * 0.05)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          At {dec(x)} the depths are {a.map((v) => dec(v)).join(", ")}, the weights {w.map((v) => dec(v)).join(", ")}
        </p>
        <p>{cut ? "Each weight ends before the border of its set, and the average is continuous." : "The second weight ends exactly at the border 0. There the average jumps from 1 to 0."}</p>
      </div>
    </>
  );
}
