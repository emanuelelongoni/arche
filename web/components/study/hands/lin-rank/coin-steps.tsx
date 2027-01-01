"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { add, many, rankOf, swap, turned, type Bits } from "./coins";
import "../lin-shared/parts.css";
import "./rank.css";

const START: Bits[] = [
  [[1, 1], [1, 0]],
  [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
];

/** A table of zeros and ones that the reader changes with steps on rows and columns, or by touching an entry. */
export default function CoinSteps() {
  const [a, set] = useState(START[0]);
  const [met, meet] = useState([START[0].join(";")]);
  const n = a.length;
  const r = rankOf(a);
  const go = (b: Bits) => {
    set(b);
    if (!met.includes(b.join(";"))) meet([...met, b.join(";")]);
  };
  const fresh = (b: Bits) => {
    set(b);
    meet([b.join(";")]);
  };
  const flip = (i: number, j: number) => fresh(a.map((row, k) => (k === i ? row.map((v, l) => (l === j ? 1 - v : v)) : row)));
  const pairs = n === 2 ? [[0, 1], [1, 0]] : [[0, 1], [1, 2], [2, 0]];
  const simple = a.every((row, i) => row.every((v, j) => v === (i === j && i < r ? 1 : 0)));
  const all = many(n, r);
  const steps = (what: string, on: (f: (b: Bits) => Bits) => Bits) => (
    <div className="steps" role="group" aria-label={`Steps with ${what}s`}>
      {pairs.map(([i, k]) => (
        <button key={`${i}${k}`} type="button" onClick={() => go(on((b) => add(b, i, k)))}>
          add {what} {i + 1} to {what} {k + 1}
        </button>
      ))}
      {pairs.slice(0, n === 2 ? 1 : 2).map(([i, k]) => (
        <button key={`s${i}${k}`} type="button" onClick={() => go(on((b) => swap(b, i, k)))}>
          exchange {what}s {i + 1} and {k + 1}
        </button>
      ))}
    </div>
  );
  return (
    <>
      <p>Take steps. Or touch an entry to begin with another matrix.</p>
      <Choose names={["2 by 2", "3 by 3"]} at={n - 2} on={(i) => fresh(START[i])} label="Size of the matrix" />
      <div className="duo duo--even">
        <div>
          <div className="coins" style={{ "--cols": n } as React.CSSProperties}>
            {a.map((row, i) =>
              row.map((v, j) => (
                <button key={`${i}${j}`} type="button" aria-pressed={v === 1} aria-label={`Row ${i + 1}, column ${j + 1}: ${v}`} onClick={() => flip(i, j)}>
                  {v}
                </button>
              )),
            )}
          </div>
          {steps("row", (f) => f(a))}
          {steps("column", (f) => turned(f(turned(a))))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            Rank {r}. No step changes this.
          </p>
          <p>{simple ? (r ? "This is the simplest one of its class: ones on the diagonal as far as they go, and then zeros." : "The zero matrix is alone in its class. Every step leaves it as it is.") : "Can you bring the ones to the beginning of the diagonal, with zeros everywhere else?"}</p>
          <p>
            Of the {2 ** (n * n)} matrices, {all} {all === 1 ? "has" : "have"} this rank. {all > 1 && (met.length === all ? "You have met them all." : `On your way you have met ${met.length} of them.`)}
          </p>
        </div>
      </div>
    </>
  );
}
