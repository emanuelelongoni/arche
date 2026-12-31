"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { times, walk } from "./chains";
import "./chains.css";

const AT = [[40, 120], [150, 40], [150, 200], [260, 160], [370, 40]], L = ["a", "c", "d", "b", "e"];
const PAIRS = AT.flatMap((_, i) => AT.map((_, j) => [i, j]).filter(([i, j]) => i < j));
const key = (i: number, j: number) => `${Math.min(i, j)}${Math.max(i, j)}`;
/** A town with five squares: open and close streets, and see how long the way takes. */
export default function OwnStreets() {
  const [open, set] = useState(["01", "13", "34"]);
  const next = AT.map((_, i) => AT.flatMap((_, j) => (i !== j && open.includes(key(i, j)) ? [j] : [])));
  const p = walk(next), there = times(p, 3)[0], back = times(p, 0)[3];
  // the streets of the part of the town in which a lies; the others play no role
  const part = new Set([0]);
  for (const x of part) next[x].forEach((y) => part.add(y));
  const e = open.filter((k) => part.has(+k[0])).length;
  const flip = (k: string) => set(open.includes(k) ? open.filter((x) => x !== k) : [...open, k]);
  const ways = there !== null && back !== null;
  return (
    <>
      <svg viewBox="0 0 410 240" className="art ch-mid" role="group" aria-label="A town with the squares a, b, c, d, e. Choose a street to open or close it.">
        {PAIRS.map(([i, j]) => {
          const k = key(i, j), on = open.includes(k), d = `M${AT[i]}L${AT[j]}`;
          return (
            <g key={k}>
              <path className={on ? "ch-a" : "ch-axis"} strokeDasharray={on ? undefined : "2 7"} d={d} />
              <path className="ch-hit" style={{ strokeWidth: 16 }} d={d} role="button" tabIndex={0} aria-pressed={on} aria-label={`street from ${L[i]} to ${L[j]}`} onClick={() => flip(k)} onKeyDown={(ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); flip(k); } }} />
            </g>
          );
        })}
        {AT.map(([x, y], i) => <g key={i} pointerEvents="none"><circle className={i === 0 || i === 3 ? "ch-fb" : "ch-soft"} cx={x} cy={y} r={16} /><text className="ch-text" style={i === 0 || i === 3 ? { fill: "var(--air)" } : undefined} x={x} y={y + 5}>{L[i]}</text></g>)}
      </svg>
      <p aria-live="polite">{ways ? `From a to b it takes ${dec(there, 2)} steps on average, and from b to a ${dec(back, 2)}. There and back it is ${dec(there + back, 2)}. The part of the town with a and b has ${e} ${e === 1 ? "street" : "streets"}, so this is ${dec((there + back) / e, 3)} for each of them.` : "There is no way from a to b."}</p>
      <p>The walker takes each street at a square with the same chance. Choose a dotted line to open a street and a green one to close it. Find a new street that makes the way from a to b longer. Can you find one that makes the last number larger?</p>
    </>
  );
}
