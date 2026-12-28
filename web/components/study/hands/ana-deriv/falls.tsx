"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { f, fall, places } from "./trembling";
import "./deriv.css";

const [L, B, S] = [40, 420, 380];

/** The reader says how close to 0. The page finds two points there between which the function falls. */
export default function Falls() {
  const [k, setK] = useState(2);
  const d = 1 / 2 ** k;
  const { n, from, to } = useMemo(() => fall(d), [d]);
  const all = useMemo(() => places(d).map((x) => `${(L + (x / d) * S).toFixed(1)} ${(B - (f(x) / d) * S * 0.72).toFixed(1)}`), [d]);
  // The second picture: the fall, and as much on both sides.
  const [a, b] = [from - (to - from) * 0.8, to + (to - from) * 0.8];
  const X = (x: number) => 30 + ((x - a) / (b - a)) * 400;
  const heights = Array.from({ length: 121 }, (_, i) => f(a + ((b - a) * i) / 120));
  const [lo, hi] = [Math.min(...heights), Math.max(...heights)];
  const Y = (y: number) => 410 - ((y - lo) / (hi - lo)) * 360;
  const digits = k + 4;
  const bound = Array.from({ length: 41 }, (_, i) => i / 40);
  const edge = (e: number) => bound.map((s) => `${L + s * S} ${(B - (s + e * 2 * d * s * s) * S * 0.72).toFixed(1)}`).join("L");
  return (
    <>
      <p>
        Which interval shall it be? Say how close to 0: up to <Scrub value={k} min={1} max={8} px={26} label="How often the interval was halved" show={(v) => <span className="fr"><sup>1</sup>⁄<sub>{2 ** v}</sub></span>} on={setK} />
      </p>
      <div className="duo duo--even">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The graph from 0 to 1/${2 ** k}, between two parabolas`}>
          <path className="axis" d={`M${L} ${B}H${L + S}M${L} ${B}V20`} />
          <path className="guide" d={`M${edge(1)}M${edge(-1)}`} />
          <path className="hop hop-a thin" d={`M${all.join("L")}`} />
          <rect className="lens-frame" x={L + (from / d) * S - 5} y={B - (f(from) / d) * S * 0.72 - 9} width={((to - from) / d) * S + 10} height={((f(from) - f(to)) / d) * S * 0.72 + 18} />
          <text x={L} y={B + 28} textAnchor="middle">0</text>
          <text x={L + S} y={B + 28} textAnchor="middle">1/{2 ** k}</text>
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The fall, magnified">
          <rect className="lens-frame" x={12} y={30} width={436} height={400} />
          <path className="hop hop-a" d={`M${heights.map((y, i) => `${X(a + ((b - a) * i) / 120).toFixed(1)} ${Y(y).toFixed(1)}`).join("L")}`} />
          <path className="guide" d={`M${X(from)} ${Y(f(from))}V430M${X(to)} ${Y(f(to))}V430`} />
          <circle className="dot-b" cx={X(from)} cy={Y(f(from))} r={7} />
          <circle className="dot-b" cx={X(to)} cy={Y(f(to))} r={7} />
        </svg>
      </div>
      <p className="cap">Left the graph on your interval, right the small frame, magnified.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">Between {dec(from, digits)} and {dec(to, digits)} it falls.</p>
        <p>
          It falls from {dec(f(from), digits)} to {dec(f(to), digits)}. Between the two points lies <span className="fr"><sup>1</sup>⁄<sub>{2 * n}π</sub></span>, where the slope is −1.
        </p>
        <p>{k < 5 ? "Come closer to 0." : "On your interval the graph looks nearly like a straight line, for the slope at 0 is 1. But the falls are still there, and they are as steep as before."}</p>
      </div>
    </>
  );
}
