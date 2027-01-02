"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { DUSTS, left } from "./dusts";
import "./length.css";

const [L, S] = [30, 900];
const DUST = DUSTS[0];

/** With finitely many intervals: what do the cuts cost, and what does the dust cost? */
export default function Price() {
  const [what, setWhat] = useState(0);
  const [n, set] = useState(2);
  const sticks = left(DUST, 0, n);
  const gaps = sticks.slice(1).map(([a], i) => [sticks[i][1], a]);
  const [cuts, rest] = [gaps, sticks].map((list) => list.reduce((s, [a, b]) => s + b - a, 0));
  // All these lengths are multiples of 1/2^15, so nothing is rounded, neither in the sums nor in what is written.
  const bar = ([a, b]: number[], name: string, y: number, i: number) => <rect key={`${name}${i}`} className={name} x={L + a * S} width={(b - a) * S} y={y} height={26} />;
  return (
    <>
      <p>
        Go shopping. Look at the cuts of the first <Scrub value={n} min={0} max={7} px={30} label="The number of steps" on={set} /> {n === 1 ? "step" : "steps"} one by one. Everything later happens inside of the sticks, and there you can only buy whole sticks.
      </p>
      <Choose names={["cover the dust", "cover the cuts"]} at={what} on={setWhat} label="What to cover" />
      <svg viewBox="0 0 960 130" className="art" role="img" aria-label="The stick, and the intervals that you buy">
        {sticks.map((s, i) => bar(s, "stick", 14, i))}
        {sticks.map((s, i) => bar(s, "bought bought-whole", 72, i))}
        {what === 1 && gaps.map((s, i) => bar(s, "bought", 72, i))}
      </svg>
      <p className="cap">Above the stick after these steps, below what you buy. The smallest cuts are too narrow to be seen here.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p>
          You buy {sticks.length} whole {sticks.length === 1 ? "stick" : "sticks"} for {String(rest)}{what === 1 && n > 0 && `, and ${gaps.length} ${gaps.length === 1 ? "cut" : "cuts"} for ${String(cuts)}`}.
        </p>
        <p className="big">Together {String(what === 1 ? rest + cuts : rest)}.</p>
        <p>
          {what === 0
            ? "With every step it becomes cheaper, and the price goes down to one half."
            : "However many steps you look at, the price stays 1. What you save on the sticks you pay for the cuts. To get away with one half, one needs a sequence of intervals without end, for example all the cuts one by one."}
        </p>
      </div>
    </>
  );
}
