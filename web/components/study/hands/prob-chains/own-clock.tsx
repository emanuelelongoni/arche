"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { dec } from "../numbers";
import { chance, last } from "./chains";
import "./chains.css";

const RUNS = 1000;
/** Which hour comes last? A thousand walks at a time. */
export default function OwnClock() {
  const [n, size] = useState(12);
  const [batch, more] = useState(0);
  const count = Array<number>(n).fill(0);
  let steps = 0;
  for (let b = 1; b <= batch; b++) { const r = chance(n * 100 + b); for (let k = 0; k < RUNS; k++) { const [x, t] = last(n, r); count[x]++; steps += t; } }
  const all = batch * RUNS, top = Math.max(2 / (n - 1), ...count.map((c) => (all ? c / all : 0)));
  return (
    <>
      <svg viewBox="0 0 330 300" className="art ch-small" role="img" aria-label={all ? `Shares of the walks for which each hour is the last one: ${count.map((c, i) => `${i || n}: ${dec((100 * c) / all, 1)} percent`).join(", ")}` : "A clock without any walks so far"}>
        {count.map((c, i) => {
          const a = (2 * Math.PI * i) / n, s = all ? c / all / top : 0, e = [Math.sin(a), -Math.cos(a)], at = (r: number) => `${(165 + r * e[0]).toFixed(1)} ${(150 + r * e[1]).toFixed(1)}`;
          return (
            <g key={i}>
              <text className="ch-text" x={(165 + 60 * e[0]).toFixed(1)} y={(155 + 60 * e[1]).toFixed(1)}>{i || n}</text>
              {s > 0 && <path className="ch-a" style={{ strokeWidth: n > 16 ? 7 : 12 }} d={`M${at(76)}L${at(76 + 62 * s)}`} />}
              {i === 0 && <circle className="ch-b" cx={165} cy={90} r={14} />}
            </g>
          );
        })}
        {all > 0 && <circle className="ch-axis" strokeDasharray="4 5" cx={165} cy={150} r={(76 + 62 / (n - 1) / top).toFixed(1)} />}
      </svg>
      <div className="ch-do"><button type="button" className="btn" disabled={batch >= 20} onClick={() => more(batch + 1)}>{batch ? "Another thousand walks" : "Let a thousand walkers go"}</button></div>
      <Dial id="ch-clock-n" label={`${n} hours on the clock.`} value={n} min={3} max={20} on={(v) => { size(v); more(0); }} says={`${n} hours`} />
      <p aria-live="polite">{all ? `After ${all} walks from the ${n}: a bar shows how often this hour was the last one, between ${dec((100 * Math.min(...count.slice(1))) / all, 1)} and ${dec((100 * Math.max(...count.slice(1))) / all, 1)} percent. One walk took ${dec(steps / all, 1)} steps on average.` : `All walks begin at the ${n}, which has the brown ring. Make your guess first.`}</p>
    </>
  );
}
