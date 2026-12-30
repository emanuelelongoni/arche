"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { orbit, shares, times } from "./positive";
import "./positive.css";

const STEPS = 7, W = 420, H = 330;
const x = (s: number) => 20 + s * 380, y = (k: number) => 24 + k * 42;
/** Two beginnings under one matrix with positive entries, and their shares step after step. */
export default function OwnBeginnings() {
  const [m, set] = useState([[1, 2], [1, 1]]);
  const [two, put] = useState([[17, 3], [1, 100]]);
  const runs = two.map((v) => orbit(m, v, STEPS));
  const gap = runs[0].map((v, k) => { const r = v.map((a, i) => a / runs[1][k][i]); return Math.max(...r) / Math.min(...r); });
  const limit = shares(orbit(m, [1, 1], 200).at(-1)!.map((a) => a / 1));
  const start = (i: number) => (
    <span>
      {[0, 1].map((j) => (
        <span key={j}>{j ? " and " : ""}<Scrub value={two[i][j]} min={1} max={100} px={5} label={`${i ? "second" : "first"} beginning, ${j ? "lower" : "upper"} number`} on={(v) => put(two.map((t, k) => (k === i ? t.map((a, l) => (l === j ? v : a)) : t)))} /></span>
      ))}
    </span>
  );
  return (
    <>
      <p>The new upper number is {m[0][0]} times the upper one plus {m[0][1]} times the lower one, and the new lower number is {m[1][0]} times the upper one plus {m[1][1]} times the lower one. Pull these four numbers, from 1 to 9, and the two beginnings.</p>
      <div className="table-of" style={{ "--n": 2 } as React.CSSProperties}>
        {m.flatMap((r, i) => r.map((a, j) => (
          <Scrub key={`${i}${j}`} value={a} min={1} max={9} label={`row ${i + 1}, column ${j + 1}`} on={(v) => set(m.map((q, k) => (k === i ? q.map((b, l) => (l === j ? v : b)) : q)))} />
        )))}
      </div>
      <p className="line-of">Green begins with {start(0)}, brown with {start(1)}.</p>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The share of the upper number, for both beginnings, step after step downwards">
          <path className="pos-axis" strokeDasharray="4 5" d={`M${dec(x(limit[0]), 1)} 8V${H - 8}`} />
          {gap.map((_, k) => <path key={k} className="pos-axis" d={`M20 ${y(k)}H400`} />)}
          {runs.map((run, i) => (
            <g key={i}>
              <path className={i ? "pos-b" : "pos-a"} strokeOpacity={0.5} d={"M" + run.map((v, k) => `${x(shares(v)[0]).toFixed(1)} ${y(k)}`).join("L")} />
              {run.map((v, k) => <circle key={k} className={i ? "pos-fill-b" : "pos-fill-a"} cx={x(shares(v)[0]).toFixed(1)} cy={y(k)} r={i ? 4 : 6} />)}
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>Each row is one step. A dot shows which share of the sum the upper number has, from 0 on the left to 1 on the right.</p>
          <p>The quotient of the greatest and the least ratio of green to brown: {gap.slice(0, 5).map((g) => dec(g, 3)).join(", ")}, …</p>
          <p>In the end the numbers grow by the factor {dec(times(m, limit)[0] / limit[0], 4)} in each step, and the upper one divided by the lower one is {dec(limit[0] / limit[1], 4)}.</p>
        </div>
      </div>
    </>
  );
}
