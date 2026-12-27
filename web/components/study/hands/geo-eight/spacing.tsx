"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { overGrid, tent, wave } from "./lattice";

const [W, MID, U] = [960, 480, 128];
const X = (x: number) => MID + U * x;
const path = (f: (x: number) => number, base: number) =>
  "M" +
  Array.from({ length: 281 }, (_, i) => -3.5 + i / 40)
    .map((x) => `${X(x).toFixed(1)} ${(base - 118 * f(x)).toFixed(1)}`)
    .join("L");

/** The points of a grid and the values of a function above them. */
const Hits = ({ f, step, base, k }: { f: (x: number) => number; step: number; base: number; k: "a" | "b" }) => (
  <>
    {Array.from({ length: 2 * Math.floor(3.5 / step) + 1 }, (_, i) => (i - Math.floor(3.5 / step)) * step).map((x, i) => (
      <g key={i}>
        <path d={`M${X(x).toFixed(1)} ${base}V${(base - 118 * f(x)).toFixed(1)}`} className={`hop hop-${k}`} />
        <circle cx={X(x).toFixed(1)} cy={(base - 118 * f(x)).toFixed(1)} r={5} className={`dot-${k}`} />
      </g>
    ))}
  </>
);

/** The reader sets the spacing of a grid on the line, and sees what is lost at each end of the chain. */
export default function Spacing() {
  const [t, set] = useState(28);
  const D = t / 20;
  const sum = overGrid(D);
  return (
    <>
      <p>
        The points of the grid stand <Scrub value={t} min={10} max={60} px={8} label="The spacing of the grid" show={(v) => dec(v / 20)} on={set} /> apart. Change the spacing.
      </p>
      <svg viewBox={`0 0 ${W} 372`} className="art" role="img" aria-label="The tent above the grid, and its transform above the dual grid">
        {[158, 330].map((y) => (
          <path key={y} d={`M20 ${y}H${W - 20}`} className="axis" />
        ))}
        <path d={path(tent, 158)} className="guide" />
        <path d={path(wave, 330)} className="guide" />
        <Hits f={tent} step={D} base={158} k="a" />
        <Hits f={wave} step={1 / D} base={330} k="b" />
        <text x={20} y={60} data-start="">
          the tent, at the multiples of {dec(D)}
        </text>
        <text x={20} y={238} data-start="">
          its transform, at the multiples of {dec(1 / D)}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        {t < 20 ? (
          <>
            <p className="big">The points stand closer than 1.</p>
            <p>Neighbours now count with positive values, and the sum above is {dec(sum)}, more than 1. Such a grid is no packing, and the chain has lost its first step.</p>
          </>
        ) : (
          <>
            <p className="big">
              1 = {dec(sum)} {t === 20 ? "=" : "≥"} {dec(1 / D)}
            </p>
            <p>
              {t === 20
                ? "Nothing is lost. The tent is 0 at every point of the grid but one, and its transform is 0 at every point of the dual grid but one."
                : `Nothing is lost in the first step, since the tent is 0 from 1 on. What is lost in the second one, ${dec(1 - 1 / D)}, stands below: the values of the transform at the points of the dual grid other than 0, multiplied by ${dec(1 / D)}. They are not all 0.`}
            </p>
          </>
        )}
      </div>
    </>
  );
}
