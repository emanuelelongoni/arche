"use client";

import { useState } from "react";
import { arrows } from "./numbers";
import "./pieces.css";

const ALL = [2, 3, 5, 7, 11, 13, 17, 19];

/** A list of different primes. An arrow goes from p to q if p divides q - 1. */
export default function PrimeLists() {
  const [on, set] = useState([3, 5, 7]);
  const list = ALL.filter((p) => on.includes(p));
  const pairs = arrows(list);
  const x = (p: number) => 34 + ALL.indexOf(p) * 47;
  return (
    <>
      <p>Touch the primes that belong to the list.</p>
      <svg viewBox="0 26 400 146" className="art movers" role="group" aria-label="Primes in a row, with arrows from p to q if p divides q minus 1">
        {pairs.map(([p, q]) => {
          const h = 106 - (x(q) - x(p)) * 0.2;
          const [a, b] = [x(p), x(q)];
          return (
            <g key={`${p}-${q}`}>
              <path d={`M${a} 122Q${(a + b) / 2} ${(2 * h - 120).toFixed(1)} ${b - 3} 118`} className="movers__way" />
              <path d={`M${b} 123l-10 -7l9 -5Z`} className="movers__tip" />
            </g>
          );
        })}
        {ALL.map((p) => (
          <g key={p} className="movers__one" role="checkbox" aria-checked={on.includes(p)} aria-label={`The prime ${p}`} tabIndex={0} onClick={() => set(on.includes(p) ? on.filter((q) => q !== p) : [...on, p])} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), set(on.includes(p) ? on.filter((q) => q !== p) : [...on, p]))}>
            <circle cx={x(p)} cy={145} r={20} className={on.includes(p) ? "movers__in" : "movers__out"} />
            <text x={x(p)} y={152}>
              {p}
            </text>
          </g>
        ))}
      </svg>
      <p className="duo__say" aria-live="polite" style={{ "--say": "4.8em" } as React.CSSProperties}>
        {list.length === 0 ? "No pieces: only the group with one element." : pairs.length === 0 ? <><b>Only one group.</b> No piece can move another, so the group is cyclic, with {list.reduce((a, b) => a * b, 1)} elements.</> : <><b>More than one group.</b> {pairs.map(([p, q]) => `${p} divides ${q} − 1`).join(", ")}. So C{sub(pairs[0][0])} can move C{sub(pairs[0][1])}.</>}
      </p>
    </>
  );
}
const sub = (n: number) => [...String(n)].map((c) => "₀₁₂₃₄₅₆₇₈₉"[Number(c)]).join("");
