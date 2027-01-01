"use client";

import { useState } from "react";
import { signed } from "../kit";
import { det, LINES, minus, onLines, orderOf, whole, type M2 } from "./solids";
import "./solids.css";

const S = 88;
const at = (x: number, y: number) => [150 + S * x, 150 - S * y];
const NEXT: Record<number, number> = { 0: 1, 1: -1, [-1]: 0 };
const PLACES = ["top left", "top right", "bottom left", "bottom right"];

/** A matrix over the numbers 0, 1, −1, the four lines that it permutes, and its negative. */
export default function TwoMatrices() {
  const [m, set] = useState<M2>([1, 1, 0, 1]);
  const good = det(m) !== 0;
  const to = good ? onLines(m) : null;
  const show = (a: M2) => (
    <span className="small-matrix">
      {a.map((x, i) => (
        <span key={i}>{signed(x)}</span>
      ))}
    </span>
  );
  const [p, q] = good ? [orderOf(m), orderOf(minus(m))] : [0, 0];
  const kind = to ? whole(to) : "";
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square solid" role="img" aria-label={to ? `The lines 1 to 4 go to the lines ${to.map((x) => x + 1).join(", ")}` : "Four lines through zero in the plane with nine points"}>
        {LINES.map(([x, y], i) => {
          const [u, v] = [at(1.32 * x, 1.32 * y), at(-1.32 * x, -1.32 * y)];
          return (
            <g key={i}>
              <path className={`line-${i}`} d={`M${u.join(" ")}L${v.join(" ")}`} />
              <text x={at(1.55 * x, 0)[0] + (i === 1 ? 16 : 0)} y={at(0, 1.52 * y)[1] + (i === 1 ? 16 : i === 0 ? -8 : 6)}>
                {i + 1}
              </text>
            </g>
          );
        })}
        {[-1, 0, 1].flatMap((x) => [-1, 0, 1].map((y) => <circle key={`${x} ${y}`} className="spot9" cx={at(x, y)[0]} cy={at(x, y)[1]} r={6} />))}
      </svg>
      <div>
        <p>Touch a number to change it.</p>
        <div className="small-matrix small-matrix--big" role="group" aria-label="Matrix">
          {m.map((x, i) => (
            <button key={i} type="button" aria-label={`Entry ${PLACES[i]}, now ${signed(x)}`} onClick={() => set(m.map((y, j) => (i === j ? NEXT[y] : y)) as M2)}>
              {signed(x)}
            </button>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {to ? (
            <>
              <p>The lines are permuted by {kind === "e" ? "e: each stays" : kind}.</p>
              <p>
                {show(m)} has order {p}, and {show(minus(m))} has order {q}.
              </p>
              <p>{p === q ? (p === 2 ? "Both squares are the unit matrix." : p === 4 ? "Both squares are the negative of the unit matrix." : "The fourth power of both is the negative of the unit matrix.") : p < q ? "The first has the smaller order." : "The second has the smaller order."}</p>
            </>
          ) : (
            <p>This matrix is not invertible. It carries the whole plane into one line or to zero.</p>
          )}
        </div>
      </div>
    </div>
  );
}
