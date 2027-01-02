"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { fourMoves, go, type P2 } from "./plane";
import "./centres.css";

const TURNS = [60, 90, 120, 180];
const [P, Q]: P2[] = [[0, 0], [1, 0]];
const FLAG: P2[] = [[0.35, 0.3], [0.35, 0.95], [0.8, 0.77], [0.35, 0.6]];
const SAY = ["The sheet lies at the beginning.", "Backwards about q.", "Then backwards about p.", "Then forwards about q.", "Then forwards about p. The flag is upright again."];
const dec = (v: number) => (Math.abs(v - Math.round(v)) < 5e-3 ? String(Math.round(v)) : `about ${v.toFixed(2)}`);

/** Four moves of a sheet of paper over two marks on the table. */
export default function FourMoves() {
  const [i, turn] = useState(2);
  const [step, take] = useState(0);
  const places = fourMoves(P, Q, TURNS[i]);
  // One scale for all steps, so that the whole way is on the picture.
  const all = [P, Q, ...places.flatMap((m) => FLAG.map((p) => go(m, p)))];
  const [x0, x1] = [Math.min(...all.map((p) => p[0])), Math.max(...all.map((p) => p[0]))];
  const [y0, y1] = [Math.min(...all.map((p) => p[1])), Math.max(...all.map((p) => p[1]))];
  const s = Math.min(420 / (x1 - x0), 260 / (y1 - y0));
  const at = ([x, y]: P2) => [240 + s * (x - (x0 + x1) / 2), 150 - s * (y - (y0 + y1) / 2)].map((v) => v.toFixed(1));
  const flag = (k: number) => `M${FLAG.map((p) => at(go(places[k], p)).join(" ")).join("L")}`;
  const gone = Math.hypot(...places[4].b);
  return (
    <>
      <Choose names={["a sixth", "a quarter", "a third", "a half"]} at={i} on={(j) => (turn(j), take(0))} label="Each turn by" />
      <svg viewBox="0 0 480 300" className="art sheet-moves" role="img" aria-label={`The flag after ${step} of four moves`}>
        {places.slice(0, step + 1).map((_, k) => (
          <path key={k} d={flag(k)} data-now={k === step ? "" : undefined} data-old={k < step ? "" : undefined} />
        ))}
        {step === 4 && <path className="way" d={`M${at(FLAG[0]).join(" ")}L${at(go(places[4], FLAG[0])).join(" ")}`} />}
        {([["p", P], ["q", Q]] as [string, P2][]).map(([n, p]) => (
          <g key={n}>
            <circle cx={at(p)[0]} cy={at(p)[1]} r={6} />
            <text x={at(p)[0]} y={Number(at(p)[1]) + 25}>
              {n}
            </text>
          </g>
        ))}
      </svg>
      <div className="choose">
        <button type="button" disabled={step === 4} onClick={() => take(step + 1)}>
          Next move
        </button>
        <button type="button" disabled={!step} onClick={() => take(0)}>
          Back to the beginning
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4em" } as React.CSSProperties}>
        <p>
          {SAY[step]} {step === 4 && `It has moved by ${dec(gone)} times the distance of the marks.`}
        </p>
      </div>
    </>
  );
}
