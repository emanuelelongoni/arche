"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { CURVES, part } from "./lines";
import "./deriv.css";

const [C, R] = [230, 200];
const few = (v: number) => dec(v, v && v < 0.01 ? 5 : 3);

/** The reader turns a line through a point of a graph, and magnifies. Which line stays with the graph? */
export default function Magnify() {
  const [i, setI] = useState(0);
  const [c, setC] = useState(0.5);
  const [k, setK] = useState(1);
  const curve = CURVES[i];
  const h = 1 / 2 ** k;
  const [left, right] = [part(curve, c, -h), part(curve, c, h)];
  const line = Array.from({ length: 201 }, (_, j) => (j - 100) / 100)
    .map((s) => [s, s ? curve.d(s * h) / h : 0])
    .filter(([, y]) => Math.abs(y) <= 1.001)
    .map(([s, y]) => `${(C + s * R).toFixed(1)} ${(C - y * R).toFixed(1)}`);
  const reach = Math.min(1, c ? 1 / Math.abs(c) : 1);
  const off = curve.slope === null ? 0 : Math.abs(c - curve.slope);
  const step = <span className="fr"><sup>1</sup>⁄<sub>{2 ** k}</sub></span>;
  return (
    <>
      <p>
        Turn the line: its slope is <Scrub value={c} min={-2} max={2} step={0.25} px={16} label="The slope of the line" on={setC} />. Then magnify <Scrub value={k} min={1} max={12} px={18} label="How often the window was halved" on={setK} /> times by two.
      </p>
      <Choose names={CURVES.map((f) => f.name)} at={i} on={(j) => (setI(j), setK(1))} label="The graph" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The graph and the line, in a window that reaches 1/${2 ** k} to each side`}>
          <rect className="pane-edge" x={C - R} y={C - R} width={2 * R} height={2 * R} />
          <path className="hop hop-b" d={`M${C - reach * R} ${C + c * reach * R}L${C + reach * R} ${C - c * reach * R}`} />
          <path className="hop hop-a" d={`M${line.join("L")}`} />
          <circle className="dot-a" cx={C} cy={C} r={7} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>The window reaches {step} to each side. For the step to its edge the line misses the graph</p>
          <p>
            on the left by {few(left)} times the step, <br />
            on the right by {few(right)} times the step.
          </p>
          {curve.slope === null ? (
            <>
              <p className="big">Magnifying changes nothing.</p>
              <p>The graph has a corner in every window. A line that goes well on one side goes wrong on the other: on one of the two sides it misses by the whole step, or by more.</p>
            </>
          ) : off ? (
            <>
              <p className="big">This part does not go to 0.</p>
              <p>The error goes to 0, because the step does. But compared with the step it goes to {dec(off, 2)}, on both sides. Try another line.</p>
            </>
          ) : (
            <>
              <p className="big">Compared with the step, the error goes to 0.</p>
              <p>{i === 3 && k < 6 ? "It does not look like it yet. This graph looks like a corner until the window is small enough. Go on." : "This line stays with the graph, and it is the only one that does. The slope is " + dec(c, 0) + "."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
