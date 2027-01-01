"use client";

import { useState } from "react";
import { monoid, powers } from "./laws";
import "../grp-solvable/solvable.css";
import "./corners.css";

const START = [
  { name: "Even or odd", m: [[1, 0, 2], [0, 1, 2]] },
  { name: "Has a occurred?", m: [[1, 1, 2], [0, 1, 2]] },
  { name: "Count to three", m: [[1, 2, 0], [0, 1, 2]] },
  { name: "Was it ab?", m: [[1, 1, 1], [0, 2, 0]] },
];

/** A machine with three states of one's own, and what the words do with them. */
export default function Machine() {
  const [m, set] = useState(START[0].m);
  const all = monoid(m);
  const run = all.map((e) => ({ ...e, ...powers(e.does) }));
  const round = run.filter((e) => e.cycle > 1);
  // x^(k+1) = x^k holds if every power has arrived by then. The neutral element has arrived at once.
  const from = Math.max(1, ...run.map((e) => e.before + 1));
  const word = (w: string) => w || "the empty word";
  return (
    <div className="duo">
      <div>
        <div className="gs-list" role="group" aria-label="Machines to begin with">
          {START.map((s) => (
            <button key={s.name} type="button" aria-pressed={String(s.m) === String(m)} onClick={() => set(s.m)}>
              {s.name}
            </button>
          ))}
        </div>
        <p>Press a number to change where the letter leads.</p>
        <table className="ac-table">
          <thead>
            <tr>
              <th scope="col">in state</th>
              {[1, 2, 3].map((s) => (
                <th key={s} scope="col">
                  {s}
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {["a", "b"].map((l, i) => (
              <tr key={l}>
                <th scope="row">
                  <i>{l}</i> leads to
                </th>
                {m[i].map((t, s) => (
                  <td key={s}>
                    <button type="button" className="ac-next" aria-label={`In state ${s + 1} the letter ${l} leads to ${t + 1}. Change it.`} onClick={() => set(m.map((row, j) => (j === i ? row.map((v, k) => (k === s ? (v + 1) % 3 : v)) : row)))}>
                      {t + 1}
                    </button>
                  </td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>
          The words do {all.length === 1 ? "only one thing" : `${all.length} different things`} with the three states. Each is a map of the states. One shortest word for each map:
        </p>
        <div className="gs-list">
          {run.slice(0, 27).map((e) => (
            <span key={e.word} data-in={e.cycle === 1 || undefined} data-miss={e.cycle > 1 || undefined}>
              {e.word || "empty"}
            </span>
          ))}
        </div>
        <p className="big">{round.length ? "In the monoid of these maps none of the laws holds." : `In the monoid of these maps x^(n+1) = x^n holds for all n ≥ ${from}.`}</p>
        <p>
          {round.length
            ? `The powers of ${word(round[0].word)} go round a cycle with ${round[0].cycle} members, for ever.`
            : "The powers of every word stop changing."}
        </p>
      </div>
    </div>
  );
}
