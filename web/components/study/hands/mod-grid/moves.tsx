"use client";

import { useState, type CSSProperties } from "react";
import { Choose, signed } from "../kit";
import { divisors, finished } from "./lattices";
import { Table } from "./parts";

const GIVEN = [
  { name: "1 2 3 / 3 2 1", m: [[1, 2, 3], [3, 2, 1]] },
  { name: "6 10 15", m: [[6, 10, 15]] },
  { name: "2, 3", m: [[2, 0], [0, 3]] },
  { name: "2, 2", m: [[2, 0], [0, 2]] },
];
const LINES = ["row", "column"] as const;

/** A matrix of whole numbers under steps that can be undone. The divisors of its minors stand beside it. */
export default function Moves() {
  const [at, choose] = useState(0);
  const [past, put] = useState<number[][][]>([GIVEN[0].m]);
  const [picked, pick] = useState<{ kind: 0 | 1; i: number }>({ kind: 1, i: 0 });
  const m = past[past.length - 1];
  const [one, two] = divisors(m);
  const { kind, i } = picked;
  const count = kind ? m[0].length : m.length;
  const act = (j: number, s: number) => {
    const next = m.map((r, a) => r.map((v, b) => v + (kind ? (b === j ? s * r[i] : 0) : a === j ? s * m[i][b] : 0) || 0));
    if (next.flat().every((v) => Math.abs(v) < 1000)) put([...past, next]);
  };
  const swap = (j: number) => put([...past, kind ? m.map((r) => r.map((_, b) => r[b === i ? j : b === j ? i : b])) : m.map((_, a) => m[a === i ? j : a === j ? i : a])]);
  const others = Array.from({ length: count }, (_, j) => j).filter((j) => j !== i);
  const steps = past.length - 1;
  return (
    <>
      <p>Bring the matrix to a diagonal in which each entry divides the next. Take one row or column. Below you can add it to another one, subtract it from that one, or exchange the two.</p>
      <Choose
        names={GIVEN.map((g) => g.name)}
        at={at}
        on={(k) => {
          choose(k);
          put([GIVEN[k].m]);
          pick({ kind: 1, i: 0 });
        }}
        label="The matrix to begin with"
      />
      <div className="duo duo--even">
        <div>
          <p className="mg-table--big">
            <Table rows={m.map((r) => r.map(signed))} label="The matrix now" />
          </p>
          <Choose
            names={[...m.map((_, k) => `row ${k + 1}`), ...m[0].map((_, k) => `column ${k + 1}`)]}
            at={kind ? m.length + i : i}
            on={(k) => pick(k < m.length ? { kind: 0, i: k } : { kind: 1, i: k - m.length })}
            label="The row or column that you take"
          />
          {others.map((j) => (
            <div key={j} className="hands__acts mg-do" role="group" aria-label={`${LINES[kind]} ${j + 1}`}>
              <span className="lab">
                {LINES[kind]} {j + 1}:
              </span>
              <button type="button" className="btn" onClick={() => act(j, 1)}>
                add
              </button>
              <button type="button" className="btn" onClick={() => act(j, -1)}>
                subtract
              </button>
              <button type="button" className="btn" onClick={() => swap(j)}>
                exchange
              </button>
            </div>
          ))}
          {!others.length && <p className="lab">There is only one row. Take a column.</p>}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p>The greatest common divisor of all entries is {one}.</p>
          {two !== null && <p>That of the 2 × 2 minors is {two}.</p>}
          <p className="big">
            {finished(m) ? "Done. This is the diagonal form, up to the signs." : steps ? `${steps} ${steps === 1 ? "step" : "steps"} so far.` : "Nothing has been done yet."}
          </p>
          <p>
            {finished(m)
              ? two === null
                ? `The first entry had to be ${one} or −${one}, and the others 0.`
                : `Without the signs the first entry is ${one}, and the product of both is ${two}. This was known before the first step.`
              : "Whatever you do, these numbers stay."}
          </p>
          {steps > 0 && (
            <p className="hands__acts">
              <button type="button" className="btn" onClick={() => put(past.slice(0, -1))}>
                undo the last step
              </button>
              <button type="button" className="btn" onClick={() => put(past.slice(0, 1))}>
                begin again
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
