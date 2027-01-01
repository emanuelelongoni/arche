"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { upTo } from "../grp-permutations/perm";
import { glass } from "./series";
import "./series.css";

const N = 8;
const [X, Y] = [(n: number) => 30 + 44 * n, (v: number) => 262 - 9 * v];

/** The roots 1 and 1 + h move together. */
export default function Meet() {
  const [k, set] = useState(10);
  const h = k / 20;
  const g = upTo(N + 1).map((n) => glass(h, n));
  return (
    <>
      <label className="zoom">
        The distance h
        <input type="range" min={0} max={20} step={1} value={20 - k} aria-valuetext={`h is ${dec(h)}`} onChange={(e) => set(20 - +e.target.value)} />
        <span style={{ minWidth: "3em" }}>{dec(h)}</span>
      </label>
      <div className="duo">
        <svg viewBox="0 0 400 290" className="art art--square plane" role="img" aria-label={`The difference divided by h, for n from 0 to 8: ${g.map((v) => dec(v)).join(", ")}`}>
          <path className="axis" d={`M20 ${Y(0)}H392`} />
          <path className="plane__side" d={`M${X(0)} ${Y(0)}L${X(N)} ${Y(N)}`} />
          {upTo(N + 1).map((n) => (
            <g key={n}>
              {g[n] < 28 && <circle cx={X(n)} cy={Math.round(Y(g[n]) * 10) / 10} r={6} className="dot-a" />}
              <text x={X(n)} y={283}>{n}</text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{h ? `At n = 8: ${dec(g[N])}` : "The sequence n."}</p>
          <p>
            {h
              ? `The powers of ${dec(1 + h)} and of 1 obey the rule with the roots 1 and ${dec(1 + h)}. The points are their difference, divided by ${dec(h)}.`
              : "The roots have met. The difference itself is 0 now, and one cannot divide by h any more. But the points have come to rest on the line, and they obey the rule with the double root 1."}
          </p>
          {h > 0 && <p>Let the two roots come together.</p>}
        </div>
      </div>
    </>
  );
}
