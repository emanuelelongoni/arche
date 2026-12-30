"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { H, W, view } from "../geo-helly/field";
import { arrows, favourite, often } from "./small";
import "../geo-helly/helly.css";
import "./incidence.css";

const LENGTHS = [1, 5, 25, 50, 65, 85, 100, 125, 325];
const v = view(10.4);
const MANY = [...Array(41).keys()].flatMap((i) => [...Array(37).keys()].map((j) => [i - 20, j - 18] as const));

/** The arrows of one length, and how often it occurs in a grid of the reader's size. */
export default function OwnArrows() {
  const [k, size] = useState(20);
  const [m, set] = useState(1);
  const a = arrows(m);
  const n = often(m, k);
  const top = favourite(k);
  return (
    <>
      <p>The square of the distance:</p>
      <Choose names={LENGTHS} at={LENGTHS.indexOf(m)} on={(i) => set(LENGTHS[i])} label="The square of the distance" />
      <div className="dial">
        <label htmlFor="grid-size">
          {k} by {k} crossings
        </label>
        <input id="grid-size" type="range" min={2} max={40} value={k} onChange={(e) => size(Number(e.target.value))} />
      </div>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`${a.length} arrows of the length √${m}`}>
          <path className="edge edge--far" d={MANY.map((q) => `M${(v.x(q) - 1).toFixed(1)} ${v.y(q).toFixed(1)}h2`).join("")} />
          <path className="edge" d={a.map((q) => v.d([[0, 0], q], false)).join("")} />
          {a.map((q) => (
            <circle key={String(q)} className="crumb" cx={v.x(q)} cy={v.y(q)} r={4} />
          ))}
          <circle className="spot" cx={v.x([0, 0])} cy={v.y([0, 0])} r={5} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">
            {n} {n === 1 ? "pair" : "pairs"}.
          </p>
          <p>There are {a.length} arrows of this length{n ? "." : ", and none of them fits into the square."}</p>
          <p>
            {n === often(top, k)
              ? "No distance occurs more often in this square."
              : `In this square √${top} occurs most often, with ${often(top, k)} pairs and ${arrows(top).length} arrows.`}
          </p>
        </div>
      </div>
    </>
  );
}
