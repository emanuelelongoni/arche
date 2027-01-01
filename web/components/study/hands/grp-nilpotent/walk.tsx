"use client";

import { useState } from "react";
import { signed } from "../kit";
import { squares, walk, type Step } from "./nilpotent";
import "./nilpotent.css";

const STEPS: Step[] = ["x", "X", "y", "Y"];

/** A product of x, y and their inverses as a walk on the grid, with the area that the corner entry counts. */
export default function Walk() {
  const [steps, set] = useState<Step[]>([]);
  const { path, c } = walk(steps);
  const [a, b] = path[path.length - 1];
  const all = [...path, [-1, -1], [4, 4]] as [number, number][];
  const low = [Math.min(...all.map((p) => p[0])), Math.min(...all.map((p) => p[1]))];
  const span = Math.max(Math.max(...all.map((p) => p[0])) - low[0], Math.max(...all.map((p) => p[1])) - low[1]);
  const u = 230 / span;
  const X = (v: number) => +(15 + (v - low[0]) * u).toFixed(1);
  const Y = (v: number) => +(245 - (v - low[1]) * u).toFixed(1);
  const lines = Array.from({ length: span + 1 }, (_, i) => i);
  const home = a === 0 && b === 0 && steps.length > 0;
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 260 260" className="art nil__small" role="img" aria-label={`A walk with ${steps.length} steps, now at ${a}, ${b}`}>
          {[...squares(steps)].map(([k, v]) => {
            const [i, j] = k.split(",").map(Number);
            return (
              <g key={k}>
                <rect x={X(i)} y={Y(j + 1)} width={u} height={u} className={v > 0 ? "nil__plus" : "nil__minus"} style={{ fillOpacity: Math.min(0.75, 0.22 * Math.abs(v)) }} />
                {Math.abs(v) > 1 && u > 20 && (
                  <text x={X(i + 0.5)} y={Y(j + 0.5) + 6}>
                    {signed(v)}
                  </text>
                )}
              </g>
            );
          })}
          {lines.map((i) => (
            <path key={i} d={`M${X(low[0] + i)} ${Y(low[1])}V${Y(low[1] + span)}M${X(low[0])} ${Y(low[1] + i)}H${X(low[0] + span)}`} className="nil__grid" />
          ))}
          <path d={`M${X(0)} ${Y(low[1])}V${Y(low[1] + span)}`} className="nil__axis" />
          <path d={`M${path.map(([p, q]) => `${X(p)} ${Y(q)}`).join("L")}`} className="nil__walk" />
          <circle cx={X(0)} cy={Y(0)} r={5} className="nil__off" />
          <circle cx={X(a)} cy={Y(b)} r={6} className="nil__on" />
        </svg>
        <div className="duo__say" style={{ "--say": "14em" } as React.CSSProperties}>
          <table className="nil__three" aria-label="The product">
            <tbody>
              <tr>
                <td>1</td>
                <td>{signed(a)}</td>
                <td data-corner>{signed(c)}</td>
              </tr>
              <tr>
                <td>0</td>
                <td>1</td>
                <td>{signed(b)}</td>
              </tr>
              <tr>
                <td>0</td>
                <td>0</td>
                <td>1</td>
              </tr>
            </tbody>
          </table>
          <p aria-live="polite">
            {steps.length} {steps.length === 1 ? "factor" : "factors"}, and {signed(c)} in the corner. {home && "The walk has come back."}
          </p>
        </div>
      </div>
      <div className="nil__acts">
      <div className="choose" role="group" aria-label="The next factor">
        {STEPS.map((s) => (
          <button key={s} type="button" disabled={steps.length >= 60} aria-label={s < "a" ? `${s.toLowerCase()} inverse` : s} onClick={() => set([...steps, s])}>
            <i>{s.toLowerCase()}</i>
            {s < "a" && <sup>−1</sup>}
          </button>
        ))}
      </div>
      <div className="choose">
        <button type="button" disabled={!steps.length} onClick={() => set(steps.slice(0, -1))}>
          One back
        </button>
        <button type="button" disabled={!steps.length} onClick={() => set([])}>
          Begin again
        </button>
      </div>
      </div>
    </>
  );
}
