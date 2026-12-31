"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod } from "./glue";
import "./glue.css";

const PAIRS = [[10, 4], [6, 9], [5, 7], [12, 8]];

function Clock({ hours, at }: { hours: number; at: number }) {
  const p = (k: number, r: number) => {
    const w = (2 * Math.PI * k) / hours;
    return [(80 + r * Math.sin(w)).toFixed(1), (80 - r * Math.cos(w)).toFixed(1)];
  };
  const h = mod(at, hours);
  return (
    <svg viewBox="0 0 160 160" className="mg" role="img" aria-label={`The clock with ${hours} hours shows ${h}`}>
      <circle cx={80} cy={80} r={74} className={h ? "g" : "l"} />
      <path d={`M80 80L${p(h, 46).join(" ")}`} className="l" />
      {Array.from({ length: hours }, (_, k) => <text key={k} x={p(k, 60)[0]} y={Number(p(k, 60)[1]) + 5}>{k}</text>)}
    </svg>
  );
}

/** One number wound round two clocks. The reader looks for the numbers at which both stand at the top. */
export default function Wind() {
  const [i, choose] = useState(0);
  const [n, set] = useState(4);
  const [p, q] = PAIRS[i];
  const both = mod(n, p) === 0 && mod(n, q) === 0;
  const go = (d: number) => set(mod(n + d, p * q));
  return (
    <>
      <Choose names={PAIRS.map((r) => r.join(", "))} at={i} on={(j) => (choose(j), set(PAIRS[j][1]))} label="The hours of the two clocks" />
      <p className="mg-eq">
        The number <Scrub value={n} min={0} max={p * q - 1} px={6} label="The number that is wound round both clocks" on={set} />
      </p>
      <div className="mg-clocks">
        {[p, q].map((s) => (
          <div key={s}>
            <Clock hours={s} at={n} />
            <button type="button" className="btn" onClick={() => go(s)}>one round more</button>
          </div>
        ))}
      </div>
      <div aria-live="polite">
        <p className="big">{both ? (n ? `Both stand at the top. ${n} = ${p} · ${n / p} = ${q} · ${n / q}` : "Both stand at the top, at the beginning.") : `One shows ${mod(n, p)}, the other one ${mod(n, q)}.`}</p>
        <p>{both && n ? `So the clock with ${q} hours loses the hour ${n / p} if one multiplies by ${p}, and the clock with ${p} hours loses the hour ${n / q} if one multiplies by ${q}.` : `Find all numbers from 0 to ${p * q - 1} at which both clocks stand at the top.`}</p>
      </div>
    </>
  );
}
