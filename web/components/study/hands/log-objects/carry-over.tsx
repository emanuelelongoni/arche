"use client";

import { useState } from "react";
import { LAWS, fails } from "../alg-laws/tables";
import { Choose } from "../kit";
import { DICTIONARIES, carried } from "./columns";
import "../alg-shared/small.css";

const B = ["red", "blue", "green"];
const make = (f: (x: number, y: number) => number) => [0, 1, 2].map((x) => [0, 1, 2].map((y) => f(x, y)));
const GIVEN = [
  { name: "the sum modulo 3", t: make((x, y) => (x + y) % 3) },
  { name: "the smaller", t: make(Math.min) },
  { name: "the first of two", t: make((x) => x) },
];

/** An operation on 0, 1, 2 is carried along a dictionary to three colours. A law that holds here holds there, and where one fails, the example is translated too. */
export default function CarryOver() {
  const [m, put] = useState(make((x, y) => Math.max(x, y)));
  const [d, setD] = useState(4);
  const f = DICTIONARIES[d];
  const c = carried(m, f);
  const table = (t: number[][], names: string[], press?: (x: number, y: number) => void) => (
    <table className="cellgrid" style={{ margin: 0 }}>
      <tbody>
        <tr>
          <th />
          {names.map((n) => (
            <th key={n}>{n}</th>
          ))}
        </tr>
        {t.map((r, x) => (
          <tr key={x}>
            <th scope="row">{names[x]}</th>
            {r.map((v, y) => (
              <td key={y}>
                {press ? (
                  <button type="button" aria-label={`${names[x]} and ${names[y]} give ${names[v]}`} onClick={() => press(x, y)}>
                    {names[v]}
                  </button>
                ) : (
                  <span className="cell">{names[v]}</span>
                )}
              </td>
            ))}
          </tr>
        ))}
      </tbody>
    </table>
  );
  return (
    <>
      <p>On the left stands an operation on 0, 1, 2. Press an entry to change it. The dictionary carries it to the three colours.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === m.join())} on={(i) => put(GIVEN[i].t)} label="An operation to begin with" />
      <Choose names={DICTIONARIES.map((g) => g.map((v) => B[v]).join(", "))} at={d} on={setD} label="What 0, 1 and 2 are called" />
      <div className="hands__acts" style={{ margin: "16px 0", gap: "18px 34px", alignItems: "flex-end" }}>
        {table(m, ["0", "1", "2"], (x, y) => put(m.map((r, i) => r.map((o, j) => (i === x && j === y ? (o + 1) % 3 : o)))))}
        {table(c, B)}
      </div>
      <div className="verdicts" aria-live="polite" style={{ minHeight: "11em", alignContent: "start" }}>
        {LAWS.slice(0, 4).flatMap((l, k) => {
          const no = fails(m, k);
          const at = no?.at.map((v, i) => `${"xyz"[i]} = ${v}`).join(", ");
          const there = no?.at.map((v, i) => `${"xyz"[i]} = ${B[f[v]]}`).join(", ");
          return [
            <span key={`${k}a`}>{l.name.replace("≈", "=")}</span>,
            <span key={`${k}b`} data-no={no ? true : undefined}>
              {no ? `fails for ${at}, and so there for ${there}` : "holds here, and so there"}
            </span>,
          ];
        })}
      </div>
    </>
  );
}
