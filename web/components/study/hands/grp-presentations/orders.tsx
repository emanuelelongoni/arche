"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { excess, size, trace } from "./groups";
import "./presentations.css";

/** The axis ends at 6. What lies farther is shown at its end. */
const X = (t: number) => 50 + ((Math.min(t, 6.15) + 2) / 8) * 540;

/** Three orders in hand, and the one number that decides. */
export default function Orders() {
  const [v, setV] = useState([2, 3, 5]);
  const [seen, setSeen] = useState<number[]>([]);
  const [l, m, n] = v;
  const set = (i: number) => (k: number) => {
    setSeen((s) => [...new Set([...s, trace(l, m, n)])].slice(-12));
    setV(v.map((x, j) => (i === j ? k : x)));
  };
  const [t, e] = [trace(l, m, n), excess(l, m, n)];
  return (
    <>
      <p className="big">
        <i>a</i> has the order <Scrub value={l} min={2} max={9} label="The order of a" on={set(0)} />, <i>b</i> has the order <Scrub value={m} min={2} max={9} label="The order of b" on={set(1)} />, <i>ab</i> has the order <Scrub value={n} min={2} max={9} label="The order of ab" on={set(2)} />.
      </p>
      <svg viewBox="0 0 640 128" className="art rules" role="img" aria-label={`The trace of the commutator is ${dec(t, 3)}`}>
        <rect className="patch" x={X(-2)} y={30} width={X(2) - X(-2)} height={44} />
        <rect className="patch patch--b" x={X(2)} y={30} width={X(6) - X(2)} height={44} />
        <path className="thin" d={`M${X(-2)} 74H${X(6)}`} />
        {[-2, -1, 0, 1, 2, 3, 4, 5, 6].map((k) => (
          <g key={k}>
            <path className={k === 2 ? "line" : "thin"} d={`M${X(k)} ${k === 2 ? 24 : 70}V80`} />
            <text x={X(k)} y={100} textAnchor="middle">{k < 0 ? `−${-k}` : k}</text>
          </g>
        ))}
        <text x={(X(-2) + X(2)) / 2} y={18} textAnchor="middle">finite</text>
        <text x={(X(2) + X(6)) / 2} y={18} textAnchor="middle">infinite</text>
        {seen.map((s) => (
          <circle key={s} className="dot dot--pale" cx={X(s)} cy={74} r="4" />
        ))}
        <circle className="dot dot--b" cx={X(t)} cy={74} r="8" />
        {t > 6 && <text x={X(t) + 14} y={56} textAnchor="end">{dec(t, 1)} →</text>}
        <text x={330} y={124} textAnchor="middle">the trace of aba⁻¹b⁻¹</text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          1/{l} + 1/{m} + 1/{n} is {e > 0 ? "greater than" : e < 0 ? "less than" : "equal to"} 1, and the trace is {Math.abs(t - Math.round(t)) < 1e-9 ? "" : "about "}{dec(t, 3)}.
        </p>
        <p className="big">
          {e > 0
            ? `The largest group with these orders has ${size(l, m, n)} elements.`
            : e === 0
              ? "The largest group is infinite, just at the border."
              : "The largest group is infinite."}
        </p>
      </div>
    </>
  );
}
