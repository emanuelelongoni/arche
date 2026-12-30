"use client";

import { useState } from "react";
import { machine } from "./nilpotent";
import "./nilpotent.css";

const EIGHT = [0, 1, 2, 3, 4, 5, 6, 7];
const START = EIGHT.map((i) => EIGHT.map((j) => +((i === 2 && j === 0) || (i === 3 && j < 2) || (i === 6 && j === 3))));
const FIRST = EIGHT.map((i) => +(i === 0 || i === 1));

/** A machine that adds to each bit some of the old bits before it, run on its own result. */
export default function Wiring() {
  const [wires, wire] = useState(START);
  const [rows, set] = useState([FIRST]);
  const back = rows.length > 1 && String(rows[rows.length - 1]) === String(rows[0]);
  const change = (next: number[][]) => (wire(next), set([rows[0]]));
  const count = rows.length - 1;
  return (
    <>
      <div className="duo">
        <div>
          <p>Row <i>i</i>, column <i>j</i>: is the old bit <i>j</i> added to bit <i>i</i>? Click to change it.</p>
          <table className="nil__wires" aria-label="The wiring">
            <thead>
              <tr>
                <td />
                {EIGHT.map((j) => (
                  <th key={j} scope="col">
                    {j + 1}
                  </th>
                ))}
              </tr>
            </thead>
            <tbody>
              {EIGHT.map((i) => (
                <tr key={i}>
                  <th scope="row">{i + 1}</th>
                  {EIGHT.map((j) => (
                    <td key={j}>
                      {j < i && <button type="button" aria-pressed={!!wires[i][j]} aria-label={`Add bit ${j + 1} to bit ${i + 1}`} onClick={() => change(wires.map((r, p) => r.map((v, q) => (p === i && q === j ? 1 - v : v))))} />}
                    </td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
        <div className="duo__say" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>The string. Click a bit of the first row to change it.</p>
          <div className="nil__bits">
            {rows.map((r, k) => (
              <div key={k}>
                {r.map((v, i) =>
                  k === 0 ? (
                    <button key={i} type="button" data-on={v || undefined} aria-pressed={!!v} aria-label={`Bit ${i + 1}`} onClick={() => set([r.map((w, j) => (j === i ? 1 - w : w))])}>
                      {v}
                    </button>
                  ) : (
                    <span key={i} data-on={v || undefined}>
                      {v}
                    </span>
                  ),
                )}
              </div>
            ))}
          </div>
          <p aria-live="polite">{count === 0 ? "No run yet." : back ? `Back after ${count} ${count === 1 ? "run" : "runs"}.` : `${count} ${count === 1 ? "run" : "runs"}, and not back yet.`}</p>
        </div>
      </div>
      <div className="choose">
        <button type="button" disabled={back} onClick={() => set([...rows, machine(wires, rows[rows.length - 1])])}>
          Run once
        </button>
        <button type="button" onClick={() => change(EIGHT.map((i) => EIGHT.map((j) => (j < i ? +(Math.random() < 0.5) : 0))))}>
          Wild wiring
        </button>
        <button type="button" onClick={() => change(EIGHT.map(() => EIGHT.map(() => 0)))}>
          No wires
        </button>
      </div>
    </>
  );
}
