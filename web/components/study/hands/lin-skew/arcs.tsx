"use client";

import { useState } from "react";
import { crossings, join, type Pair } from "./skew";
import "../lin-wedge/wedge.css";

const X = (i: number) => 24 + 44 * i;

/** Six points in a row, joined in pairs by arcs. Two pressed points become partners. */
export default function Arcs() {
  const [ps, put] = useState<Pair[]>([[0, 1], [2, 3], [4, 5]]);
  const [held, hold] = useState<number | null>(null);
  const [seen, see] = useState<string[]>([JSON.stringify([[0, 1], [2, 3], [4, 5]])]);
  const n = crossings(ps);
  const press = (i: number) => {
    if (held === null) return hold(i);
    const q = join(ps, held, i);
    hold(null);
    put(q);
    const name = JSON.stringify(q);
    if (!seen.includes(name)) see([...seen, name]);
  };
  return (
    <>
      <svg viewBox="0 0 268 158" className="lw" style={{ maxWidth: 430 }} role="group" aria-label="Six points in a row">
        {ps.map(([a, b]) => {
          const r = (X(b) - X(a)) / 2;
          return <path key={a} className="l" d={`M${X(a)} 122A${r} ${r} 0 0 1 ${X(b)} 122`} />;
        })}
        {[0, 1, 2, 3, 4, 5].map((i) => {
          const mate = ps.find((p) => p.includes(i))!.find((x) => x !== i)!;
          return (
            <g key={i} role="button" tabIndex={0} aria-pressed={held === i} aria-label={`Point ${i + 1}, partner of ${mate + 1}`} onClick={() => press(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(i))}>
              <circle cx={X(i)} cy={122} r={18} fill="transparent" />
              <circle cx={X(i)} cy={122} r={7} className={held === i ? "b" : "a"} />
              <text x={X(i)} y={150}>{i + 1}</text>
            </g>
          );
        })}
      </svg>
      <div aria-live="polite">
        <p>{n === 0 ? "No crossing" : n === 1 ? "One crossing" : `${n} crossings`}. The term of the Pfaffian is</p>
        <p className="big">{n % 2 ? "− " : "+ "}{ps.map(([a, b]) => <span key={a}><i>a</i><sub>{a + 1}{b + 1}</sub> </span>)}</p>
        <p>{held === null ? "Press two points to make them partners. Their old partners are joined too." : `Point ${held + 1} is chosen. Press its new partner.`} You have seen {seen.length} of the 15 pairings.</p>
      </div>
    </>
  );
}
