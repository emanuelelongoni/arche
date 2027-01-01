"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose } from "../kit";
import { LAWS, fails, type Table } from "./tables";
import "../alg-shared/small.css";

const make = (f: (x: number, y: number) => number): Table => [0, 1, 2].map((x) => [0, 1, 2].map((y) => f(x, y)));
const GIVEN = [
  { name: "the game", t: make((x, y) => (x === y ? x : (y + 3 - x) % 3 === 1 ? x : y)) },
  { name: "the first of two", t: make((x) => x) },
  { name: "the sum modulo 3", t: make((x, y) => (x + y) % 3) },
  { name: "the smaller", t: make(Math.min) },
];

/** A product on three elements that the reader makes up, and which laws hold in it: what holds gives no derivation of what fails. */
export default function OwnTable() {
  const [t, put] = useState<Table>(make((x, y) => (2 * x + 2 * y) % 3));
  const all = LAWS.map((_, k) => fails(t, k));
  const yes = LAWS.filter((_, k) => !all[k]).map((l) => l.name);
  const no = LAWS.filter((_, k) => all[k]).map((l) => l.name);
  const letters = ["x", "y", "z"];
  return (
    <>
      <p>Make up a product on the three elements 0, 1, 2. Press an entry to change it. In the row of x and the column of y stands xy.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === t.join())} on={(i) => put(GIVEN[i].t)} label="A product to begin with" />
      <div className="duo duo--even">
        <table className="cellgrid" style={{ fontSize: 19 }}>
          <tbody>
            <tr>
              <th />
              {[0, 1, 2].map((y) => (
                <th key={y}>{y}</th>
              ))}
            </tr>
            {t.map((row, x) => (
              <tr key={x}>
                <th scope="row">{x}</th>
                {row.map((v, y) => (
                  <td key={y}>
                    <button type="button" style={{ minWidth: 56, minHeight: 52 }} aria-label={`${x} times ${y} is ${v}`} onClick={() => put(t.map((r, i) => (i === x ? r.map((o, j) => (j === y ? (o + 1) % 3 : o)) : r)))}>
                      {v}
                    </button>
                  </td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <div className="verdicts">
            {LAWS.map((l, k) => {
              const f = all[k];
              return [
                <span key={`${k}a`}>{l.name}</span>,
                <span key={`${k}b`} data-no={f ? true : undefined}>
                  {f ? `no: for ${f.at.map((v, i) => `${letters[i]} = ${v}`).join(", ")} the sides are ${f.l} and ${f.r}` : "holds"}
                </span>,
              ];
            })}
          </div>
          <p>
            {!yes.length
              ? "None of the five holds. So this table says nothing yet about what follows from what."
              : !no.length
                ? "All five hold, so this table refutes nothing."
                : `So from ${listed(yes)}${yes.length > 1 ? " together" : ""} nobody will ever derive ${no.length > 1 ? `${no.slice(0, -1).join(", ")} or ${no.at(-1)}` : no[0]}.`}
          </p>
        </div>
      </div>
    </>
  );
}
