"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { diagonal, entry, left } from "./near";

const [ROWS, COLUMNS] = [64, 5];
const X = (k: number) => 40 + 62 * k;
const Y = (r: number) => 8 + 6 * r;

/** Cross out rows column by column, and pick one row after every step. */
export default function Diagonal() {
  const [steps, setSteps] = useState(1);
  const [keep, setKeep] = useState([0, 1, 1, 0, 1]);
  const picked = diagonal(keep, steps);
  const rows = Array.from({ length: ROWS }, (_, r) => r);
  const still = rows.filter((r) => left(r, keep, steps)).length;
  return (
    <>
      <p>
        The table has only light and dark entries. Steps done: <Scrub value={steps} min={0} max={COLUMNS} px={26} label="The number of steps" on={setSteps} />. In each column you decide what stays. A column has settled when only one colour is left in it.
      </p>
      <div className="choose" role="group" aria-label="What stays in each column">
        {keep.map((c, k) => (
          <button key={k} type="button" aria-label={`Column ${k + 1} keeps the ${c ? "dark" : "light"} entries. Change this.`} onClick={() => setKeep(keep.map((v, j) => (j === k ? 1 - v : v)))}>
            {k + 1}: {c ? "dark" : "light"}
          </button>
        ))}
      </div>
      <div className="duo">
        <svg viewBox="0 0 460 402" className="art art--square" role="img" aria-label={`After ${steps} steps ${still} of the first 64 rows are left. The rows picked are ${picked.map((r) => r + 1).join(", ") || "none"}.`}>
          {rows.map((r) => {
            const on = left(r, keep, steps);
            return (
              <g key={r} style={{ opacity: on ? 1 : 0.08 }}>
                {keep.map((_, k) => (
                  <rect key={k} className={entry(r, k) ? "rl-dot--ink" : "rl-wash"} x={X(k)} y={round(Y(r))} width="58" height="5" />
                ))}
              </g>
            );
          })}
          {picked.map((r, i) => (
            <g key={i}>
              <path className="rl-b" d={`M30 ${Y(r) + 2.5}H354`} style={{ opacity: 0.35 }} />
              <circle className="rl-dot--b" cx="372" cy={Y(r) + 2.5} r="5" />
              <text className="rl-left" x="386" y={Y(r) + 8}>
                row {r + 1}
              </text>
            </g>
          ))}
        </svg>
        <Said tall="14em">
          <p className="big">
            {still} of the first 64 rows {still === 1 ? "is" : "are"} left.
          </p>
          <p>The real table goes on without end, downwards and to the right, and after every step endlessly many rows are left.</p>
          <p>{steps < 2 ? "After each step one row is picked: the first one that is left and stands below the rows already picked. Do more steps." : `The picked rows are ${picked.map((r) => r + 1).join(", ")}. Look at column 2, from the second picked row on. Which entries do they have there, and why?`}</p>
        </Said>
      </div>
    </>
  );
}
