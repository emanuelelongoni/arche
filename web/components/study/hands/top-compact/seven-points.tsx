"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { EDGES, NAMES, POINTS, clashes } from "./spindle";
import "./seven-points.css";

const COLOURS = ["green", "orange", "white", "grey"];
const START = [0, 1, 2, 0, 1, 2, 0];
const [CX, CY, U] = [150, 165, 190];
// The common corner stands on the left, and the pairs of triangles point to the right.
const at = (i: number) => ({ x: CX + U * POINTS[i][0], y: CY - U * POINTS[i][1] });

/** Seven points, joined if their distance is 1. Three colours leave at least one bad pair, four do not. */
export default function SevenPoints() {
  const [c, set] = useState(START);
  const [four, allow] = useState(0);
  const many = four ? 4 : 3;
  const bad = clashes(c);
  const next = (i: number) => set(c.map((k, j) => (j === i ? (k + 1) % many : k)));
  return (
    <>
      <p>Touch a point to change its colour.</p>
      <Choose names={["three colours", "four colours"]} at={four} on={(i) => (allow(i), i === 0 && set(c.map((k) => Math.min(k, 2))))} label="How many colours" />
      <svg viewBox="0 0 640 330" className="art seven" role="group" aria-label="Seven points and eleven segments of length 1">
        {EDGES.map(([a, b]) => (
          <path key={`${a}${b}`} className={c[a] === c[b] ? "edge edge--bad" : "edge"} d={`M${at(a).x} ${at(a).y}L${at(b).x} ${at(b).y}`} />
        ))}
        {POINTS.map((_, i) => (
          <g key={i} className={`dab c${c[i]}`} transform={`translate(${at(i).x} ${at(i).y})`} role="button" tabIndex={0} aria-label={`${NAMES[i]}, ${COLOURS[c[i]]}`} onClick={() => next(i)} onKeyDown={(e) => (e.key === " " || e.key === "Enter") && (e.preventDefault(), next(i))}>
            <circle r={18} />
            <text y={6}>{NAMES[i]}</text>
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.6em" } as React.CSSProperties}>
        <p className="big">{bad.length ? `${bad.length === 1 ? "One pair" : `${bad.length} pairs`} at distance 1 with the same colour.` : "All eleven pairs are well coloured."}</p>
        <p>{bad.length ? `Look at ${bad.map(([a, b]) => `${NAMES[a]} and ${NAMES[b]}`).join(", ")}.${four ? " The fourth colour can help." : ""}` : "This needed the fourth colour."}</p>
      </div>
    </>
  );
}
