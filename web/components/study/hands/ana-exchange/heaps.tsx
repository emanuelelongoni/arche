"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { atMost } from "../at-most";
import { dec } from "../numbers";
import { goal, heap } from "./tables";
import "./exchange.css";

const [L, W] = [40, 80];
const KS = Array.from({ length: 11 }, (_, k) => k);

/** The heaps of the generous bank under their ceiling, for the reader's x and n. */
export default function Heaps() {
  const [x, setX] = useState(2);
  const [n, setN] = useState(4);
  const top = Math.max(...KS.map((k) => goal(k, Math.abs(x))));
  const M = x < 0 ? 190 : 345;
  const Y = (v: number) => M - (v / top) * (x < 0 ? 150 : 310);
  const total = (1 + x / n) ** n;
  const gap = Math.max(...KS.map((k) => Math.abs(goal(k, x) - heap(n, k, x))));
  return (
    <>
      <p>
        Take <i>x</i> = <Scrub value={x} min={-4} max={4} step={0.5} px={16} label="The number x" show={(v) => dec(v, v % 1 ? 1 : 0)} on={setX} /> and <i>n</i> = <Scrub value={n} min={1} max={100} px={6} label="The number n" on={setN} />.
      </p>
      <svg viewBox="0 0 960 400" className="art" role="img" aria-label={`The heaps 0 to 10 for n = ${n}, and the ceiling`}>
        <path className="axis" d={`M${L} ${M}H${L + 11 * W}`} />
        {KS.map((k) => {
          const [v, c] = [heap(n, k, x), goal(k, Math.abs(x))];
          return (
            <g key={k}>
              <rect className="strip" x={L + k * W + 12} width={W - 24} y={Math.min(Y(v), M)} height={Math.abs(Y(v) - M)} />
              <path className="ceiling" d={`M${L + k * W + 6} ${Y(c)}H${L + (k + 1) * W - 6}${x < 0 ? `M${L + k * W + 6} ${Y(-c)}H${L + (k + 1) * W - 6}` : ""}`} />
              <text x={L + (k + 0.5) * W} y={392} textAnchor="middle">{k}</text>
            </g>
          );
        })}
      </svg>
      <p className="cap">The heaps number 0 to 10. The dark lines are the ceiling{x < 0 ? ", above and below" : ""}. It does not move when n changes.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p>
          All heaps together make (1 + <i>x</i>/<i>n</i>)<sup><i>n</i></sup> = {dec(total, 4)}. Their limits together make {dec(Math.exp(x), 4)}.
        </p>
        <p className="big">{x === 0 ? "Without interest there is only the first heap." : n === 1 ? "Two heaps, and no others yet." : `No heap is farther than ${atMost(gap, gap < 0.01 ? 4 : 2)} from its limit.`}</p>
        <p>{x === 0 ? "Take another x." : x < 0 ? "The heaps change their signs, and the ceiling is one for the sizes. The theorem does not ask for more." : "If n grows, no heap shrinks, and each stays under its ceiling. The ceiling has a finite sum. So nothing can walk away."}</p>
      </div>
    </>
  );
}
