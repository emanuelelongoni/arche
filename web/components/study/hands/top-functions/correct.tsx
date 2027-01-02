"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { GIVEN, N, PIECES, after } from "./rounds";
import "./correct.css";

const ROUNDS = [0, 1, 2, 3, 5, 12];
const X = (i: number) => 60 + (540 * i) / N;
const Y = (v: number) => 130 - 100 * v;
const EDGE = (v: number) => Y(Math.max(-1.15, Math.min(1.15, v)));

/** A function on a closed set, and the sum of the first corrections on the whole interval. */
export default function Correct() {
  const [which, setWhich] = useState(0);
  const [at, setAt] = useState(1);
  const n = ROUNDS[at];
  const sum = after(which, n);
  const f = GIVEN[which].at;
  let worst = 0;
  for (const [a, b] of PIECES) for (let i = a; i <= b; i++) worst = Math.max(worst, Math.abs(f(i / N) - sum[i]));
  const band = (2 / 3) ** n;
  const line = (a: number, b: number, v: (i: number) => number) => Array.from({ length: b - a + 1 }, (_, k) => `${X(a + k).toFixed(1)} ${Y(v(a + k)).toFixed(1)}`).join("L");
  return (
    <>
      <p>The function is given only on the green set. The other line is the sum of the corrections so far, and it is defined everywhere. It is calculated at 401 points, which are joined by straight lines.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={which} on={setWhich} label="The given function" />
      <Choose names={ROUNDS.map((r) => (r === 1 ? "1 round" : `${r} rounds`))} at={at} on={setAt} label="How many rounds" />
      <svg viewBox="0 0 640 290" className="art correct" role="group" aria-label="The given function and the sum of the corrections">
        <path className="guide" d={`M60 ${Y(1)}H600M60 ${Y(0)}H600M60 ${Y(-1)}H600`} />
        {PIECES.map(([a, b], i) =>
          a === b ? (
            <g key={i}>
              <path className="band" d={`M${X(a)} ${EDGE(f(a / N) - band)}V${EDGE(f(a / N) + band)}`} />
              <circle className="given" cx={X(a)} cy={Y(f(a / N))} r="6" />
              <circle className="set" cx={X(a)} cy={260} r="6" />
            </g>
          ) : (
            <g key={i}>
              <path className="between" d={`M${line(a, b, (j) => Math.min(1.15, f(j / N) + band))}L${Array.from({ length: b - a + 1 }, (_, k) => `${X(b - k).toFixed(1)} ${EDGE(f((b - k) / N) - band).toFixed(1)}`).join("L")}Z`} />
              <path className="value" d={`M${line(a, b, (j) => f(j / N))}`} />
              <path className="set" d={`M${X(a)} 260H${X(b)}`} />
            </g>
          ),
        )}
        <path className="sum" d={`M${line(0, N, (i) => sum[i])}`} />
        {[1, 0, -1].map((v) => (
          <text key={v} x={48} y={Y(v) + 6} textAnchor="end">
            {v < 0 ? "−1" : v}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          Largest error at the calculated points ≈ {dec(worst, 5)}. The error is at most (2/3)<sup>{n}</sup> ≈ {dec(band, 5)}.
        </p>
        <p>{n === 0 ? "Nothing is done yet. All values lie between −1 and 1." : `The pale band shows the bound after ${n === 1 ? "one round" : `${n} rounds`}. Each round makes the bound smaller by one third. The picture cuts the band off at 1.15 and −1.15.`}</p>
      </div>
    </>
  );
}
