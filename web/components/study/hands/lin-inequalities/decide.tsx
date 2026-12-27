"use client";

import { Fragment } from "react";
import { Choose, Frac, Scrub, kept } from "../kit";
import { Planes } from "./planes";
import { decide, type Row } from "./rows";

const GIVEN: { name: string; rows: Row[] }[] = [
  { name: "a triangle", rows: [{ a: [1, 1], b: 5 }, { a: [-1, 2], b: -1 }, { a: [0, -1], b: 2 }] },
  { name: "nearly", rows: [{ a: [2, 1], b: 3 }, { a: [-1, -2], b: -5 }, { a: [-1, 1], b: 1 }] },
  { name: "opposite", rows: [{ a: [2, -1], b: 1 }, { a: [-2, 1], b: -2 }, { a: [1, 0], b: 4 }] },
];
const own = kept({ rows: GIVEN[0].rows });

/** Three inequalities of the reader's own: a common solution, or the weights that show that there is none. */
export default function Decide() {
  const { rows } = own.use();
  const { x, y } = decide(rows);
  const put = (i: number, f: (r: Row) => Row) => own.set({ rows: rows.map((r, k) => (k === i ? f(r) : r)) });
  const same = (r: Row[]) => JSON.stringify(r) === JSON.stringify(rows);
  return (
    <>
      <p>Change the numbers. The answer is a point or a list of weights.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.rows))} on={(i) => own.set({ rows: GIVEN[i].rows })} label="A system to begin with" />
      <div className="duo">
        <Planes rows={rows} point={x && [x[0].n / x[0].d, x[1].n / x[1].d]} label={x ? "Three half planes and a common point" : "Three half planes without a common point"} />
        <div>
          <div className="system" role="group" aria-label="The system">
            {rows.map((r, i) => (
              <Fragment key={i}>
                {[0, 1].map((j) => (
                  <Fragment key={j}>
                    <Scrub value={r.a[j]} min={-5} max={5} px={18} label={`Inequality ${i + 1}, factor of x${j + 1}`} on={(v) => put(i, (o) => ({ ...o, a: o.a.map((w, k) => (k === j ? v : w)) }))} />
                    <span>
                      <i>x</i>
                      <sub>{j + 1}</sub> {j === 0 ? "+" : "≤"}
                    </span>
                  </Fragment>
                ))}
                <Scrub value={r.b} min={-9} max={9} px={14} label={`Inequality ${i + 1}, right side`} on={(v) => put(i, (o) => ({ ...o, b: v }))} />
                <small>{y ? `times ${y[i]}` : ""}</small>
              </Fragment>
            ))}
          </div>
          <div aria-live="polite" style={{ minHeight: "7em" }}>
            {x ? (
              <>
                <p className="big">
                  (<Frac {...x[0]} />, <Frac {...x[1]} />)
                </p>
                <p>is a common solution. Put it in and check.</p>
              </>
            ) : (
              <>
                <p className="big">0 ≤ −{Math.abs(rows.reduce((s, r, i) => s + r.b * y![i], 0))}</p>
                <p>There is no solution. This is the sum with the weights {y!.join(", ")}, which come from removing one unknown after the other.</p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
