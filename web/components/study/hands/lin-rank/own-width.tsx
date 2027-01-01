"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { QQ, q, reduce, times } from "../lin-shared/exact";
import { Combination, OwnTable, Table, Triple, whole } from "../lin-shared/parts";
import { Exact } from "../lin-shared/written";
import "../lin-invariant/invariant.css";
import "./rank.css";

const GIVEN = [
  { name: "width 2", b: [[1, 0], [2, 1], [1, 3]], c: [[1, 2, 0, 1], [0, 1, 1, -1]] },
  { name: "wider than needed", b: [[1, 2], [2, 4], [3, 6]], c: [[1, 0, 1, 2], [1, 1, 0, 1]] },
  { name: "all zero", b: [[1, 1], [2, 2], [1, 1]], c: [[1, 0, 2, 1], [-1, 0, -2, -1]] },
];
const exact = (a: number[][]) => a.map((r) => r.map((x) => q(x)));

/** A tall and a low matrix of the reader's own, their product, and one row or column of it read as a combination. */
export default function OwnWidth() {
  const [{ b, c }, set] = useState<{ b: number[][]; c: number[][] }>(GIVEN[0]);
  const [[row, at], look] = useState<[boolean, number]>([true, 1]);
  const a = times(QQ, exact(b), exact(c));
  const { R, pivots } = reduce(QQ, a);
  const r = pivots.length;
  const parts = row ? c : [0, 1].map((l) => b.map((s) => s[l]));
  const by = row ? b[at] : c.map((s) => s[at]);
  const line = row ? a[at] : a.map((s) => s[at]);
  const box = (name: string, x: React.ReactNode) => (
    <span className="named">
      <i>{name}</i> = {x}
    </span>
  );
  const buttons = (what: string, n: number, isRow: boolean) => (
    <div className="steps" role="group" aria-label={`A ${what} of A`}>
      {Array.from({ length: n }, (_, i) => (
        <button key={i} type="button" aria-pressed={row === isRow && at === i} onClick={() => look([isRow, i])}>
          {what} {i + 1}
        </button>
      ))}
    </div>
  );
  return (
    <>
      <p>
        Pull at the entries of <i>B</i> and <i>C</i>, and choose a row or a column of the product. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.b.join(";") === b.join(";") && g.c.join(";") === c.join(";"))} on={(i) => set(GIVEN[i])} label="Two matrices to begin with" />
      <div className="named__row width">
        {box("B", <OwnTable of={b} on={(to) => set({ b: to, c })} min={-6} max={6} name={(i, j) => `B, row ${i + 1}, column ${j + 1}`} lit={(i) => row && i === at} />)}
        {box("C", <OwnTable of={c} on={(to) => set({ b, c: to })} min={-6} max={6} name={(i, j) => `C, row ${i + 1}, column ${j + 1}`} lit={(_, j) => !row && j === at} />)}
        {box("BC", <Table of={a.map((s, i) => s.map(([n], j) => <span key={j} data-lit={(row ? i : j) === at || undefined}>{whole(n)}</span>))} />)}
      </div>
      {buttons("row", 3, true)}
      {buttons("column", 4, false)}
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p>
          {row ? "Row" : "Column"} {at + 1} of the product is made of the {row ? <>rows of <i>C</i></> : <>columns of <i>B</i></>}:
        </p>
        <p className="big">
          <Triple v={line.map(([n]) => n)} /> = <Combination of={parts.map((v, l) => ({ c: q(by[l]), v: <Triple v={v} /> }))} />
        </p>
        {r === 2 ? (
          <p>The rank is 2. Two rows are enough for all three rows, two columns for all four columns, and one is not enough.</p>
        ) : r === 1 ? (
          <>
            <p>But the rank is only 1. All rows are multiples of one row, all columns of one column, and width 1 is enough:</p>
            <p className="product">
              <Exact of={a.map((s) => [s[pivots[0]]])} /> · <Exact of={[R[0]]} />
            </p>
          </>
        ) : (
          <p>The product is the zero matrix, of rank 0. No row and no column is needed.</p>
        )}
      </div>
    </>
  );
}
