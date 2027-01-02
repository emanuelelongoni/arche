"use client";

import { Fragment } from "react";
import { kept } from "../kit";
import { equal, spell, times, type H } from "./glass";
import "./projective.css";

const own = kept({ a: 4, b: 2 });
const SOME: H[] = [[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 1, 1, 0]];
const NAMES = ["2", "i", "j", "k", "1 + i", "i + j"];

/** Two quaternions for the figure of Pappus: the product in both orders, and whether the figure closes. */
export default function TwoOrders() {
  const { a, b } = own.use();
  const [l, m] = [SOME[a], SOME[b]];
  const [lm, ml] = [times(l, m), times(m, l)];
  const closes = equal(lm, ml);
  const count = SOME.flatMap((x) => SOME.filter((y) => equal(times(x, y), times(y, x)))).length;
  return (
    <>
      <p>Each cell is a figure of Pappus over the quaternions, with λ from the row, μ from the column, and a = c′ = 1. Touch one. The green ones close.</p>
      <div className="duo">
        <div className="geo-orders" style={{ gridTemplateColumns: "2.9em repeat(6, minmax(0, 1fr))" }} role="group" aria-label="Pairs of quaternions">
          <span />
          {NAMES.map((n) => (
            <span key={n}>{n}</span>
          ))}
          {SOME.map((x, i) => (
            <Fragment key={i}>
              <span>{NAMES[i]}</span>
              {SOME.map((y, j) => {
                const on = equal(times(x, y), times(y, x));
                return (
                  <button key={j} type="button" aria-pressed={i === a && j === b} data-on={on || undefined} aria-label={`λ = ${NAMES[i]}, μ = ${NAMES[j]}: ${on ? "closes" : "does not close"}`} onClick={() => own.set({ a: i, b: j })}>
                    {on ? "=" : "≠"}
                  </button>
                );
              })}
            </Fragment>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{closes ? "The figure closes." : "The figure does not close."}</p>
          <p>
            With λ = {NAMES[a]} and μ = {NAMES[b]} we get λμ = <b>{spell(lm)}</b> and μλ = <b>{spell(ml)}</b>.
          </p>
          <p>
            So C = ({spell(ml)}, 0) and A′ = (0, {spell(lm)}), and {closes ? "CA′ is parallel to AC′." : "CA′ is not parallel to AC′, although the other two pairs of lines are parallel."}
          </p>
          <p>{count} of the 36 figures close. Over a field all would.</p>
        </div>
      </div>
    </>
  );
}
