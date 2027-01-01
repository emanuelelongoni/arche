"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { OwnTable } from "../lin-shared/parts";
import { det, good, part, size } from "./minors";
import "./rank.css";

const GIVEN = [
  { name: "the matrix of the text", a: [[1, 2, 3], [2, 4, 6], [1, 1, 1]] },
  { name: "1 to 9", a: [[1, 2, 3], [4, 5, 6], [7, 8, 9]] },
  { name: "with a gap", a: [[0, 1, 2], [0, 0, 1], [0, 0, 0]] },
  { name: "rank 1", a: [[1, 2, 3], [2, 4, 6], [-1, -2, -3]] },
];
const ways = [1, 9, 9, 1];

/** A matrix of the reader's own, and a square part of it that they choose by touching rows and columns. */
export default function OwnParts() {
  const [a, set] = useState(GIVEN[0].a);
  const [rows, pickRows] = useState([0, 1]);
  const [cols, pickCols] = useState([0, 1]);
  const toggle = (l: number[], i: number) => (l.includes(i) ? l.filter((x) => x !== i) : [...l, i].sort());
  const square = rows.length === cols.length;
  const k = rows.length;
  const d = square ? det(part(a, rows, cols)) : 0;
  const r = size(a);
  const n = square ? good(a, k).length : 0;
  const row = (what: string, l: number[], on: (l: number[]) => void) => (
    <div className="steps" role="group" aria-label={`Chosen ${what}s`}>
      {[0, 1, 2].map((i) => (
        <button key={i} type="button" aria-pressed={l.includes(i)} onClick={() => on(toggle(l, i))}>
          {what} {i + 1}
        </button>
      ))}
    </div>
  );
  return (
    <>
      <p>Pull at the entries, and choose rows and columns. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join(";") === a.join(";"))} on={(i) => set(GIVEN[i].a)} label="A matrix to begin with" />
      <div className="duo duo--even">
        <div className="crossing">
          <OwnTable of={a} on={set} lit={(i, j) => rows.includes(i) && cols.includes(j)} />
          {row("row", rows, pickRows)}
          {row("column", cols, pickCols)}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {square ? (
            <>
              <p className="big">{k ? `This part has the determinant ${signed(d)}.` : "The empty part has the determinant 1."}</p>
              <p>
                {d
                  ? `So the rank is at least ${k}.${k === r ? (k === 3 ? " More is not possible." : ` And it is not more: ${k === 2 ? "the determinant of the whole is 0" : `all parts of size ${k + 1} have the determinant 0`}.`) : " Is there a larger part with a determinant other than 0?"}`
                  : n
                    ? `This alone says nothing. Of the ${ways[k]} parts of size ${k}, ${n === 1 ? "one has" : `${n} have`} a determinant other than 0. Find ${n === 1 ? "it" : "one"}.`
                    : `${k === 3 ? "This is the only part of size 3" : `All ${ways[k]} parts of size ${k} have the determinant 0`}. So the rank is less than ${k}.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">This part is not square.</p>
              <p>
                You have chosen {rows.length} {rows.length === 1 ? "row" : "rows"} and {cols.length} {cols.length === 1 ? "column" : "columns"}. A determinant needs as many of each.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
