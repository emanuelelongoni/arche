"use client";

import { useState } from "react";
import { Several } from "../alg-shared/press";
import { GATES, built, reason } from "./fits";
import "../alg-shared/small.css";

const POS = ["00", "01", "10", "11"];

/** The reader fills the box with gates and makes a wish with two switches: a way to build it, or the list of all that can be built as the reason why not. */
export default function OwnGates() {
  const [on, put] = useState([true, false, false, false]);
  const [f, wish] = useState([0, 1, 1, 1]);
  const gates = [0, 1, 2, 3].filter((g) => on[g]);
  const all = built(gates);
  const way = all.find((a) => a.row.join() === f.join());
  const why = way ? null : reason(gates, f);
  const n = all.length;
  return (
    <>
      <p>Which gates are in the box? The last kind, g, gives current if exactly one or all three of its wires have it.</p>
      <Several names={GATES.map((g) => g.name)} on={on} flip={(i) => put(on.map((o, j) => (i === j ? !o : o)))} label="Gates in the box" />
      <div className="duo duo--even">
        <table className="cellgrid">
          <thead>
            <tr>
              <th />
              {POS.map((p) => (
                <th key={p}>{p}</th>
              ))}
            </tr>
          </thead>
          <tbody>
            <tr>
              <th scope="row">your wish</th>
              {f.map((v, i) => (
                <td key={i}>
                  <button type="button" aria-label={`At ${POS[i]} the lamp is ${v ? "on" : "off"}`} data-other onClick={() => wish(f.map((o, j) => (i === j ? 1 - o : o)))}>
                    {v}
                  </button>
                </td>
              ))}
            </tr>
            <tr>
              <th colSpan={5} style={{ padding: "8px 0 2px", fontStyle: "italic" }}>
                {n === 16 ? "all sixteen can be built" : `all that can be built: ${n}`}
              </th>
            </tr>
            {(n === 16 ? all.filter((a) => a === way) : all).map((a) => (
              <tr key={a.row.join()}>
                <th scope="row" style={{ whiteSpace: "normal", maxWidth: 150, fontSize: 14 }}>{a.how.length < 24 ? a.how : ""}</th>
                {a.row.map((v, i) => (
                  <td key={i}>
                    <span className="cell" style={{ minHeight: 26 }} data-lit={a === way || undefined}>
                      {v}
                    </span>
                  </td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{way ? "It can be built." : "It cannot be built."}</p>
          {way ? (
            <p>{way.how.length < 60 ? `One way: ${way.how}.` : "There is a way, though the one that was found first is long."}</p>
          ) : (
            <>
              <p>The reason is the list itself. {gates.length ? "Every gate in the box makes rows of the list out of rows of the list." : "With no gates at all there are only the two wires."} Your wish makes its own row out of the rows of x and y, and this row is missing.</p>
              <p>{why ? `There is a shorter reason: what can be built has a property that your wish has not. ${why.says}` : "None of the usual short reasons will do here. The list still does."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
