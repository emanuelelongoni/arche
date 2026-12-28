"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { commuting, one, span, times, type Matrix } from "./matrices";
import "./mod-scalars.css";

const GIVEN: { name: string; t: Matrix }[] = [
  { name: "from the opening", t: [1, 1, 0, 0, 1, 0, 0, 0, 1] },
  { name: "one after another", t: [0, 0, 1, 1, 0, 0, 0, 1, 0] },
  { name: "1, 1, 2", t: [1, 0, 0, 0, 1, 0, 0, 0, 2] },
  { name: "the identity", t: one(3) },
];

/** The reader's own matrix, what commutes with it, and what commutes with all of that. */
export default function Sheet() {
  const [t, set] = useState(GIVEN[0].t);
  const sheet = commuting([t], 3);
  const back = span(commuting(sheet, 3), 3);
  const [many, few] = [3 ** sheet.length, back.length];
  const square = times(t, t);
  const says = few === 3 ? <>These are the multiples of 1, for <i>T</i> is one of them itself.</> : few === 9 ? <>These are the matrices <i>a</i> + <i>bT</i>. Here <i>T</i><sup>2</sup> is among them already.</> : <>These are the matrices <i>a</i> + <i>bT</i> + <i>cT</i><sup>2</sup>, all different. {many === 27 && "And they are the sheet itself."}</>;
  return (
    <>
      <p>Press an entry to change it. We count modulo 3.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === t.join())} on={(i) => set(GIVEN[i].t)} label="A matrix to begin with" />
      <div className="duo">
        <div className="pair">
          <span>
            <i>T</i> =
          </span>
          <div className="entries" role="group" aria-label="The matrix T">
            {t.map((v, k) => (
              <button key={k} type="button" aria-label={`Row ${Math.floor(k / 3) + 1}, column ${(k % 3) + 1}: ${v}`} onClick={() => set(t.map((u, j) => (j === k ? (u + 1) % 3 : u)))}>
                {v}
              </button>
            ))}
          </div>
          <span className="lab">
            <i>T</i>
            <sup>2</sup> has the rows {[0, 3, 6].map((i) => square.slice(i, i + 3).join(" ")).join(", ")}
          </span>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
          <p className="big">
            {many} matrices commute with <i>T</i>, and {few} with all of these.
          </p>
          <p>{says}</p>
        </div>
      </div>
      <div className="grids" role="img" aria-label={`The ${few} matrices that commute with everything on the sheet`} style={{ minHeight: 104, alignContent: "start" }}>
        {back.map((m) => (
          <span key={m.join("")} className="grid-3">
            {m.map((v, k) => (
              <span key={k}>{v}</span>
            ))}
          </span>
        ))}
      </div>
    </>
  );
}
