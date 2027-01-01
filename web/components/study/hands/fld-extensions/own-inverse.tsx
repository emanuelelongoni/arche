"use client";

import { inverse, ROOTS, said, times, value, zero, type Four } from "../fld-shared/four";
import { PullFour, ownFour } from "../fld-shared/own-four";
import { signed } from "../kit";
import { dec } from "../numbers";
import "../fld-shared/tables.css";

const own = ownFour([1, 0, 0, 1]);
const GIVEN: { name: string; a: Four }[] = [
  { name: "1 + √6", a: [1, 0, 0, 1] },
  { name: "the one of the beginning", a: [3, -1, 5, -7] },
  { name: "a rational one", a: [5, 0, 0, 0] },
  { name: "0", a: [0, 0, 0, 0] },
];
const BASIS: Four[] = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
const near = (v: number) => dec(v, Math.abs(v) < 0.01 ? 6 : 4);

/** The reader's own number, what it does to the basis, and its inverse. */
export default function OwnInverse() {
  const { a } = own.use();
  const inv = zero(a) ? null : inverse(a);
  const rows = BASIS.map((b) => times(a, b));
  return (
    <>
      <PullFour own={own} max={9} given={GIVEN}>
        Pull the numbers, and see what multiplication by it does.
      </PullFour>
      <div className="duo duo--even">
        <table className="coords">
          <thead>
            <tr>
              <th>your number times</th>
              {ROOTS.map((r) => (
                <th key={r}>{r || 1}</th>
              ))}
            </tr>
          </thead>
          <tbody>
            {rows.map((r, i) => (
              <tr key={i}>
                <th>{ROOTS[i] || 1}</th>
                {r.map((n, j) => (
                  <td key={j}>{signed(n)}</td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as React.CSSProperties}>
          {inv ? (
            <>
              <p className="lab">1 divided by your number is</p>
              <p className="big">{inv.under === 1 ? said(inv.top) : `(${said(inv.top)}) / ${inv.under}`}</p>
              <p>
                {a.slice(1).every((n) => !n)
                  ? "Your number is rational. It multiplies every coordinate by the same number, and so does its inverse."
                  : `Your number is about ${near(value(a))}, and this is about ${near(1 / value(a))}. It solves the four equations, one for each column: the first must add up to 1, the others to 0.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">The only one without an inverse.</p>
              <p>Multiplication by 0 sends all four to 0. It loses everything, and the 1 is not reached. All other choices of the four numbers have an inverse.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
