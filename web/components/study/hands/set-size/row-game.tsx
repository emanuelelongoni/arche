"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "./size.css";

const N = 6;
const FIRST = [0, 1, 1, 0, 1, 0];

/** The game with rows: one side writes a row, the other answers with one sign of a single row. The reader can play either side. */
export default function RowGame() {
  const [side, setSide] = useState(0);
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
  const begin = (s: number) => {
    setSide(s);
    setRows([s ? Array(N).fill(0) : Array.from({ length: N }, () => Math.round(Math.random()))]);
    setOwn([]);
  };
  // On the other side the last row is still being written. The page looks at one sign of it.
  const i = own.length;
  const flip = (j: number) => setRows(rows.map((r, k) => (k === i ? r.map((x, l) => (l === j ? 1 - x : x)) : r)));
  const hand = () => {
    const now = [...own, 1 - rows[i][i]];
    setOwn(now);
    if (now.length < N) setRows([...rows, Array.from({ length: N }, (_, j) => now[j] ?? 0)]);
  };
  return (
    <>
      <div className="hands__acts">
        <Choose label="What you write" names={["you write one row", "you write the six rows"]} at={side} on={begin} />
      </div>
      <div className="duo">
        <div className="rowgame" role="table" aria-label="The rows of the game">
          {Array.from({ length: N }, (_, i) => (
            <div role="row" key={i} data-same={i === same || undefined}>
              <span role="rowheader">{i + 1}</span>
              {Array.from({ length: N }, (_, j) => (
                <b role="cell" key={j} data-on={over && i === j ? "" : undefined}>
                  {side === 1 && !over && i === own.length ? (
                    <button type="button" onClick={() => flip(j)} aria-label={`Sign ${j + 1} of your row ${i + 1}: ${rows[i][j]}. Change it`}>
                      {rows[i][j]}
                    </button>
                  ) : (
                    (rows[i]?.[j] ?? "·")
                  )}
                </b>
              ))}
            </div>
          ))}
          <div role="row" className="rowgame__own" data-same={same >= 0 || undefined}>
            <span role="rowheader">{side ? "I" : "you"}</span>
            {Array.from({ length: N }, (_, j) => (
              <b role="cell" key={j}>
                {own[j] ?? "·"}
              </b>
            ))}
          </div>
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            <p className="big">{!over ? `Round ${own.length + 1}` : same >= 0 === (side === 0) ? "I win." : "You win."}</p>
            <p>
              {side === 1
                ? over
                  ? "My row is none of yours. Of each of your rows I have looked only at the shaded sign. Would it help you to know that beforehand?"
                  : `Press the signs of your row number ${i + 1} to change them, and hand it in. You win if my row is one of yours at the end.`
                : !over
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
              <button type="button" onClick={() => begin(side)}>
                Play again
              </button>
            ) : side === 1 ? (
              <button type="button" onClick={hand}>
                Hand in the row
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
    </>
  );
}
