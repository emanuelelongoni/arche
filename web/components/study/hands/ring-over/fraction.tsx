"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { CURVES } from "./over";
import "./over.css";

const S = 38;
const near = (v: number) => `${Math.abs(Number(v.toFixed(2)) - v) < 1e-9 ? "=" : "≈"} ${dec(v)}`;
/** A point that runs along a curve, and a fraction that has no value at one place. */
export default function Fraction() {
  const [i, choose] = useState(0);
  const [f, take] = useState(0);
  const [k, move] = useState(12);
  const C = CURVES[i], t = k / 10;
  const [x, y] = C.at(t);
  const line: string[] = [];
  for (let n = -170; n <= 170; n++) { const [a, b] = C.at(n / 100); line.push(`${(a * S).toFixed(1)} ${(-b * S).toFixed(1)}`); }
  const at = C.special.includes(t);
  const v = f ? C.steep(t) : C.slope(t);
  return (
    <>
      <Choose names={CURVES.map((c) => c.name)} at={i} on={(j) => (choose(j), move(12))} label="The curve" />
      <Choose names={["the fraction y/x", "the fraction y/x²"]} at={f} on={take} label="The fraction" />
      <div className="duo">
        <svg viewBox="-60 -165 190 330" className="ro" style={{ maxWidth: 330 }} role="img" aria-label={`${C.name} with the point (${dec(x)}, ${dec(y, 3)})`}>
          <path className="g" d="M-58 0H128M0 -163V163" />
          <path className="l" d={`M${line.join("L")}`} />
          <path className="o" d={`M${-40} ${40 * t}L${120} ${-120 * t}`} />
          <circle className="b" cx={x * S} cy={-y * S} r={5} />
        </svg>
        <div className="duo__say">
          <p>Move the point: <Scrub value={k} min={-16} max={16} label="Place of the point on the curve" show={() => `(${dec(x)}, ${dec(y, 3)})`} on={move} /></p>
          <div aria-live="polite">
            <p className="big">{at ? "Here the fraction says 0/0." : `${f ? "y/x²" : "y/x"} ${near(v as number)}`}</p>
            <p>{at ? "Go one step to each side. What do the values tell?" : "Go through the point (0, 0), and watch the value on both sides."}</p>
            <p>{at ? "The orange line has the slope that the values y/x come near to." : "The orange line runs through (0, 0) and the point. Its slope is y/x."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
