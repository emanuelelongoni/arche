"use client";

import { useState } from "react";
import "./size.css";

const N = 6;
const FIRST = [0, 1, 1, 0, 1, 0];

/** The game with rows: the page writes a row, the reader answers with one sign of a single row. */
export default function RowGame() {
  const [rows, setRows] = useState([FIRST]);
  const [own, setOwn] = useState<number[]>([]);
  const over = own.length === N;
  const same = rows.findIndex((r) => over && r.every((x, i) => x === own[i]));
  const crossed = over && rows.every((r, i) => r[i] !== own[i]);
  // Each new row repeats the reader's signs so far and guesses the others.
  const play = (x: number) => {
    const now = [...own, x];
    setOwn(now);
    if (now.length < N) setRows([...rows, Array.from({ length: N }, (_, i) => now[i] ?? Math.round(Math.random()))]);
  };
  const again = () => {
    setRows([Array.from({ length: N }, () => Math.round(Math.random()))]);
    setOwn([]);
  };
  return (
    <div className="duo">
      <div className="rowgame" role="table" aria-label="The rows of the game">
        {Array.from({ length: N }, (_, i) => (
          <div role="row" key={i} data-same={i === same || undefined}>
            <span role="rowheader">{i + 1}</span>
            {Array.from({ length: N }, (_, j) => (
              <b role="cell" key={j} data-on={over && i === j ? "" : undefined}>
                {rows[i]?.[j] ?? "·"}
              </b>
            ))}
          </div>
        ))}
        <div role="row" className="rowgame__own" data-same={same >= 0 || undefined}>
          <span role="rowheader">you</span>
          {Array.from({ length: N }, (_, j) => (
            <b role="cell" key={j}>
              {own[j] ?? "·"}
            </b>
          ))}
        </div>
      </div>
      <div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="big">{!over ? `Round ${own.length + 1}` : same >= 0 ? "I win." : "You win."}</p>
          <p>
            {!over
              ? `I have written my row number ${rows.length}. Now write your sign number ${own.length + 1}.`
              : same >= 0
                ? `Your row is my row number ${same + 1}.`
                : crossed
                  ? "Your row is none of mine. You differ from each row at one of the shaded places. Is that luck?"
                  : "Your row is none of mine. Could you have been sure of that before the last round?"}
          </p>
        </div>
        <div className="hands__acts rowgame__acts">
          {over ? (
            <button type="button" onClick={again}>
              Play again
            </button>
          ) : (
            [0, 1].map((x) => (
              <button type="button" key={x} onClick={() => play(x)} aria-label={`Write ${x}`}>
                {x}
              </button>
            ))
          )}
        </div>
      </div>
    </div>
  );
}
