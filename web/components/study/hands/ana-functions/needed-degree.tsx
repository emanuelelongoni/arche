"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { needed, SPEEDS, type Curve } from "./speeds";
import "./functions.css";

const CURVES: { id: Curve; name: string; says: string }[] = [
  { id: "corner", name: "|x|, a corner", says: "The slope jumps. For large degrees, twice the degree leaves about half of the error." },
  { id: "bend", name: "x|x|, the corner in the slope", says: "The slope is a corner. For large degrees, twice the degree leaves about a quarter of the error." },
  { id: "growth", name: "eˣ, smooth", says: "All derivatives exist and stay below 3. Here each degree more divides the error by more than 4, and soon by more than 10." },
  { id: "hill", name: "1/(1 + 25x²), a smooth hill", says: "All derivatives exist, but the higher ones are huge. From degree 2 to degree 17 the hill is harder than the corner, and from degree 18 to 31 it is easier." },
];
const TOLERANCES = [0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001];
const [L, R, TOP, FLOOR] = [66, 440, 30, 290];
const LAST = 31;
const X = (n: number) => L + 8 + (n / LAST) * (R - L - 16);
/** From 2 down to one ten thousandth, each power of ten equally high. */
const Y = (e: number) => TOP + ((Math.log10(2) - Math.log10(e)) / (Math.log10(2) + 4)) * (FLOOR - TOP);

/** The best errors for each degree, and the smallest degree that is enough for the reader's tolerance. */
export default function NeededDegree() {
  const [c, setC] = useState(0);
  const [t, setT] = useState(4);
  const { id, says } = CURVES[c];
  const tol = TOLERANCES[t];
  const n = needed(id, tol);
  const y = Y(tol).toFixed(1);
  return (
    <>
      <Choose names={CURVES.map((k) => k.name)} at={c} on={setC} label="The curve over the interval from −1 to 1" />
      <p>
        The error may be at most <Scrub value={t} min={0} max={TOLERANCES.length - 1} px={22} label="The greatest error that is allowed" show={(i) => String(TOLERANCES[i])} on={setT} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 350" className="art art--square" role="img" aria-label={`The best errors down to 0.0001 for the degrees up to ${LAST}, and the tolerance ${tol}`}>
          <path className="axis" d={`M${L} ${TOP}V${FLOOR}H${R}`} />
          {[1, 0.1, 0.01, 0.001, 0.0001].map((e) => (
            <g key={e}>
              <path className="guide" d={`M${L} ${Y(e).toFixed(1)}H${R}`} />
              <text x={L - 8} y={(Y(e) + 6).toFixed(1)} className="af-right">
                {e === 0.0001 ? "0.0001" : e}
              </text>
            </g>
          ))}
          <path className="af-goal af-goal--b" d={`M${L} ${y}H${R}`} />
          {SPEEDS[id].map((e, k) => e >= 1e-4 && <circle key={k} cx={X(k).toFixed(1)} cy={Y(e).toFixed(1)} r={k === n ? 7 : 4} className={k === n ? "af-full--b" : "af-full"} />)}
          {[0, 10, 20, 30].map((k) => (
            <text key={k} x={X(k).toFixed(1)} y={FLOOR + 28}>
              {k}
            </text>
          ))}
          <text x={R} y={FLOOR + 52} className="af-right">
            degree
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{n === null ? `Degree ${LAST} is not enough.` : n === 0 ? "A constant is enough." : `Degree ${n} is enough, and degree ${n - 1} is not.`}</p>
          <p>{says}</p>
          <p>Each step down on the scale at the side makes the error ten times smaller.</p>
        </div>
      </div>
    </>
  );
}
