"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { surcharges, type Table } from "./sums";
import "./linearise.css";

const NAMES = ["child, short trip", "child, long trip", "adult, short trip", "adult, long trip"];
const more = (v: number) => (v === 0 ? "nothing" : `${Math.abs(v)} ${v > 0 ? "more" : "less"}`);
const higher = (v: number) => (v === 0 ? "the same" : `${v > 0 ? "higher" : "lower"} by ${Math.abs(v)}`);

/** Four prices of the reader's own, compared by rows and by columns. */
export default function Prices() {
  const [t, set] = useState<Table>([2, 5, 3, 9]);
  const s = surcharges(t);
  const cell = (i: number) => (
    <td>
      <Scrub value={t[i]} min={0} max={20} label={NAMES[i]} on={(v) => set(t.map((x, j) => (j === i ? v : x)) as Table)} />
    </td>
  );
  return (
    <div className="duo">
      <table className="fares">
        <tbody>
          <tr>
            <th aria-label="passenger" />
            <th>short trip</th>
            <th>long trip</th>
          </tr>
          <tr>
            <th>child</th>
            {cell(0)}
            {cell(1)}
          </tr>
          <tr>
            <th>adult</th>
            {cell(2)}
            {cell(3)}
          </tr>
        </tbody>
      </table>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p>
          An adult pays {more(s.adult[0])} on the short trip, and {more(s.adult[1])} on the long one. So on the long trip this surcharge is {higher(s.adult[1] - s.adult[0])}.
        </p>
        <p>
          The long trip costs a child {more(s.long[0])}, and an adult {more(s.long[1])}. So for an adult this surcharge is {higher(s.long[1] - s.long[0])}.
        </p>
        <p className="big">{s.both === 0 ? "No difference, both times." : `Both times ${Math.abs(s.both)}.`}</p>
      </div>
    </div>
  );
}
