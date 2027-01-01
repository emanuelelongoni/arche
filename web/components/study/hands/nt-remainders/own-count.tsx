"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { quadric, span } from "./classes";
import "./remainders.css";

const NAMES = ["x²", "y²", "z²", "xy", "yz", "zx", "x", "y", "z", ""];
const START: Record<string, number[]> = {
  "the example": [1, 1, 1, 1, 0, 0, 3, 0, 0, 5],
  "x² + yz": [1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  "x² − 3": [1, 0, 0, 0, 0, 0, 0, 0, 0, 4],
};
const P = 7;

/** Ten coefficients of the reader's choice, and the zeros modulo 7 in seven layers. */
export default function OwnCount() {
  const [c, set] = useState(START["the example"]);
  const layers = span(P).map((x) => span(P * P).filter((i) => !quadric(c, x, i % P, Math.floor(i / P), P)));
  const total = layers.reduce((s, l) => s + l.length, 0);
  const quadratic = c.slice(0, 6).some(Boolean);
  const names = Object.keys(START);
  return (
    <>
      <Choose names={names} at={names.findIndex((n) => START[n].every((v, i) => v === c[i]))} on={(i) => set(START[names[i]])} label="Examples" />
      <p className="rm-eq rm-wrap">
        {c.map((v, i) => (
          <span key={i}>
            <Scrub value={v} min={0} max={P - 1} label={NAMES[i] ? `The coefficient of ${NAMES[i]}` : "The constant term"} on={(n) => set(c.map((w, j) => (j === i ? n : w)))} />
            <i>{NAMES[i]}</i>
            {i < 9 && " + "}
          </span>
        ))}
      </p>
      <svg viewBox="0 0 860 150" className="art rm-layers" role="img" aria-label={`Seven layers with ${layers.map((l) => l.length).join(", ")} zeros`}>
        {layers.map((l, x) => (
          <g key={x} transform={`translate(${14 + 122 * x} 6)`}>
            {span(P * P).map((i) => {
              const on = l.includes(i);
              return <circle key={i} cx={(i % P) * 15 + 4} cy={96 - Math.floor(i / P) * 15} r={on ? 6 : 2} data-on={on || undefined} />;
            })}
            <text x={49} y={136}>
              {l.length}
            </text>
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as CSSProperties}>
        <p className="big">
          {total === 0 ? "There is no zero, and 0 is a multiple of 7." : `${layers.map((l) => l.length).join(" + ")} = ${total} = 7 · ${total / P}`}
        </p>
        <p>{quadratic ? "The layers are x = 0, …, 6. Change one coefficient, and watch the sum." : total === P ** 3 ? "All coefficients are 0, and every point is a zero." : "The degree is smaller than two now. The sum is still a multiple of 7."}</p>
      </div>
    </>
  );
}
