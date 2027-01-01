"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { fill } from "./margins";
import "./systems.css";

const GIVEN = [
  { name: "12, 15, 19", c: [12, 15, 19] },
  { name: "12, 15, 18", c: [12, 15, 18] },
];

/** Three by three numbers with given sums. The reader chooses four of them, and the others are forced. */
export default function OwnSums() {
  const [r, rows] = useState([6, 15, 24]);
  const [c, cols] = useState(GIVEN[0].c);
  const [own, set] = useState([1, 2, 4, 5]);
  const { table, byRow, byColumn } = fill(own, r, c);
  const [R, C] = [r, c].map((l) => l.reduce((a, b) => a + b, 0));
  const pull = (v: number, label: string, on: (v: number) => void) => <Scrub value={v} min={-30} max={40} px={14} label={label} on={on} />;
  const to = (l: number[], i: number) => (v: number) => l.map((o, k) => (k === i ? v : o));
  return (
    <>
      <p>Choose the sums and four of the numbers. The other five are then forced. Or begin with the column sums</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.join() === c.join())} on={(i) => cols(GIVEN[i].c)} label="Column sums to begin with" />
      <div className="duo duo--even">
        <div className="sums">
          {table.map((s, i) => (
            <div key={i} className="sums__row">
              {s.map((v, j) => (
                <span key={j} data-forced={i > 1 || j > 1 || undefined} data-clash={(i === 2 && j === 2 && byRow !== byColumn) || undefined}>
                  {i < 2 && j < 2 ? pull(v, `Row ${i + 1}, column ${j + 1}`, (n) => set(to(own, i * 2 + j)(n))) : i === 2 && j === 2 && byRow !== byColumn ? "?" : signed(v)}
                </span>
              ))}
              <b>{pull(r[i], `Sum of row ${i + 1}`, (n) => rows(to(r, i)(n)))}</b>
            </div>
          ))}
          {c.map((v, j) => (
            <b key={j}>{pull(v, `Sum of column ${j + 1}`, (n) => cols(to(c, j)(n)))}</b>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{R === C ? "There is such a table." : "There is no such table."}</p>
          {R === C ? (
            <p>The last number is asked for twice, by its row and by its column. Both ask for {signed(byRow)}. This is so for every choice of the four numbers.</p>
          ) : (
            <p>
              The last number would have to be {signed(byRow)} for its row and {signed(byColumn)} for its column. Other numbers do not help: the difference is always {Math.abs(R - C)}.
            </p>
          )}
          <p>
            The rows add up to {signed(R)}, and the columns to {signed(C)}.
          </p>
        </div>
      </div>
    </>
  );
}
