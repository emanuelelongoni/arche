"use client";

import { useState, type ReactNode } from "react";
import { Choose } from "../kit";
import { gcd } from "../numbers";
import { POLYNOMIALS, colours, pieces } from "./colours";
import "./adjoin.css";

const name = ([n, rest]: [number, string]): ReactNode => (
  <span className="adj__poly">
    X<sup>{n}</sup>
    {rest}
  </span>
);
const names = POLYNOMIALS.map((p) => name(p.x));

/** Two polynomials of the reader's choice, and all pairs of their roots. Pairs that satisfy the same rational equations have the same number. */
export default function Pairs() {
  const [f, setF] = useState(5);
  const [g, setG] = useState(4);
  const [F, G] = [POLYNOMIALS[f], POLYNOMIALS[g]];
  const table = colours(F.roots, G.roots);
  const p = pieces(table);
  const [m, n] = [F.roots.length, G.roots.length];
  const sum = (of: "row" | "column") => p.map((x) => x[of]).sort((a, b) => a - b).join(" + ");
  const [W, H] = [360, 310];
  const s = Math.min(44, 252 / m);
  const [x0, y0] = [W / 2 - (n * s) / 2, 40];
  return (
    <>
      <p className="lab">For the rows</p>
      <Choose names={names} at={f} on={setF} label="The polynomial for the rows" />
      <p className="lab">For the columns</p>
      <Choose names={names} at={g} on={setG} label="The polynomial for the columns" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art" role="img" aria-label={`A table with ${m} rows and ${n} columns. ${p.map((x, i) => `The number ${i + 1} stands ${x.row} times in each row and ${x.column} times in each column.`).join(" ")}`}>
          <text x={W / 2} y={22} className="cap">
            roots of the second
          </text>
          {table.map((row, r) =>
            row.map((k, c) => (
              <g key={`${r} ${c}`}>
                <rect x={x0 + c * s + 2} y={y0 + r * s + 2} width={s - 4} height={s - 4} rx={6} className={`adj__cell adj__cell--${k}`} />
                <text x={x0 + (c + 0.5) * s} y={y0 + (r + 0.5) * s + 6} className={`adj__no adj__no--${k}`}>
                  {k + 1}
                </text>
              </g>
            )),
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{p.length === 1 ? "One number only: no help, in either direction." : `${p.length} numbers, so ${p.length} pieces on both sides.`}</p>
          <p>
            A root of {names[f]} breaks {f === g ? "the same polynomial" : names[g]} into pieces of degree {sum("row")}, read along a row.
            {f !== g && (
              <>
                {" "}
                A root of {names[g]} breaks {names[f]} into {sum("column")}, read down a column.
              </>
            )}
          </p>
          <p>
            {f === g
              ? "In its own field a polynomial has at least one root, so at least one piece has degree 1."
              : p.length === 1
                ? gcd(m, n) === 1
                  ? `It could not be otherwise: ${m} and ${n} have no common divisor except 1.`
                  : `The common divisor ${gcd(m, n)} of the degrees does not exclude help, but there is none.`
                : `Count the ones in the whole table: ${m} rows with ${p[0].row} each, or ${n} columns with ${p[0].column} each.`}
          </p>
        </div>
      </div>
    </>
  );
}
