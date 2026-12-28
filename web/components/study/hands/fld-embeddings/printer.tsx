"use client";

import { useState } from "react";
import { ROOTS, said } from "../fld-shared/four";
import "../fld-shared/tables.css";

/** The equations that the book contains: what stands left, and the sign that the right side gets. */
const LAWS: { left: [number, number]; factor: number; right: number }[] = [
  { left: [1, 2], factor: 1, right: 3 },
  { left: [1, 3], factor: 2, right: 2 },
  { left: [2, 3], factor: 3, right: 1 },
];

/** The reader is the printer: a sign for each of three roots, and what becomes of three equations. */
export default function Printer() {
  const [s, put] = useState([1, -1, 1, 1]);
  const good = s[1] * s[2] === s[3];
  const root = (i: number) => said([0, 1, 2, 3].map((j) => (j === i ? s[i] : 0)));
  const minus = s.filter((n) => n < 0).length;
  return (
    <>
      <p>Now you are the printer. Press a root, and it changes its sign in the whole book.</p>
      <p className="hands__acts">
        {[1, 2, 3].map((i) => (
          <button key={i} type="button" className="btn btn--primary keep" aria-label={`Change the sign of ${ROOTS[i]}`} onClick={() => put(s.map((n, j) => (j === i ? -n : n)))}>
            {ROOTS[i]} ↦ {root(i)}
          </button>
        ))}
      </p>
      <div className="duo duo--even">
        <div className="eqs">
          {LAWS.map(({ left: [i, j], factor, right }) => {
            const now = s[i] * s[j];
            const says = (n: number) => said([0, 1, 2, 3].map((k) => (k === right ? n * factor : 0)));
            return (
              <p key={right} data-breaks={now !== s[right] || undefined}>
                <span className="keep">
                  {[i, j].map((k, n) => (
                    <span key={k}>
                      {n > 0 && " · "}
                      {s[k] < 0 ? `(${root(k)})` : root(k)}
                    </span>
                  ))}{" "}
                  = {says(s[right])}
                </span>{" "}
                {now === s[right] ? "" : `is false. The left side is ${says(now)}.`}
              </p>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
          <p className="big">{good ? (minus ? "Nobody notices with these three." : "Nothing has changed.") : "All three equations break."}</p>
          <p>
            {good
              ? minus
                ? "Two of the three signs are changed. In each equation all three roots occur, so two signs change, and they cancel."
                : "Change one sign, and then repair the book with a second one."
              : `${minus === 1 ? "One sign is" : "Three signs are"} changed. Each equation contains all three roots, and so ${minus === 1 ? "one minus sign" : "an odd number of minus signs"} is left over.`}
          </p>
        </div>
      </div>
    </>
  );
}
