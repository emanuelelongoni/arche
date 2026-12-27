"use client";

import { type ReactNode, useState } from "react";
import { Tap } from "../grp-permutations/draw";
import type { Graph } from "./graph";
import "./net.css";

/** Points and lines. `line` says how the i-th line looks, `look` how a point looks; without `press` it is a picture. */
export function Net({ g, at, W, H, r = 18, line, look, names, press, held, label, under, children }: { g: Graph; at: number[][]; W: number; H: number; r?: number; line?: (i: number) => string; look?: (x: number) => string; names?: (x: number) => ReactNode; press?: (x: number) => void; held?: number | null; label: string; under?: ReactNode; children?: ReactNode }) {
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square rings" role={press ? "group" : "img"} aria-label={label}>
      {under}
      {g.l.map(([a, b], i) => (
        <path key={`${a} ${b}`} className={`pway ${line?.(i) ?? ""}`} d={`M${at[a].join(" ")}L${at[b].join(" ")}`} />
      ))}
      {at.slice(0, g.n).map(([x, y], i) => {
        const dot = (
          <>
            <circle r={r} className={`spot ${held === i ? "spot--other" : (look?.(i) ?? "")}`} />
            <text y={7}>{names ? names(i) : i + 1}</text>
          </>
        );
        return press ? (
          <Tap key={i} x={x} y={y} r={r + 8} label={`Point ${i + 1}`} pressed={held === i} on={() => press(i)}>
            {dot}
          </Tap>
        ) : (
          <g key={i} transform={`translate(${x} ${y})`}>
            {dot}
          </g>
        );
      })}
      {children}
    </svg>
  );
}

/** Two points are pressed one after the other. */
export function usePairs(on: (a: number, b: number) => void) {
  const [held, hold] = useState<number | null>(null);
  return {
    held,
    drop: () => hold(null),
    press: (x: number) => {
      if (held === null) return hold(x);
      if (held !== x) on(held, x);
      hold(null);
    },
  };
}
export const words = (g: Graph) => `Lines: ${g.l.map(([a, b]) => `${a + 1} and ${b + 1}`).join(", ") || "none"}`;
