"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import "../ana-rates/rates.css";
import { asked, bump } from "./speeds";

const GIVEN = [
  { name: "half as fast", v: 50 },
  { name: "a little slower", v: 90 },
  { name: "c", v: 100 },
  { name: "half as fast again", v: 150 },
];
const [L, W] = [20, 420];
const X = (x: number) => L + ((x + 1.5) / 7) * W;
const shape = (middle: number, floor: number, tall: number) => `M${Array.from({ length: 141 }, (_, i) => -1.5 + (i * 7) / 140).map((x) => `${X(x).toFixed(1)} ${(floor - tall * bump(x - middle)).toFixed(1)}`).join("L")}`;
const TALL = 60;

/** An electric bump that runs with a speed of the reader's choice, and the magnetic bumps that two laws ask for. */
export default function OwnSpeed() {
  const [{ v, at }, put] = useState({ v: 60, at: 25 });
  const { third, fourth } = asked(v / 100);
  const same = v === 100;
  const way = ((v / 100) * at) / 100 * 2.2;
  return (
    <>
      <p>
        An electric bump runs to the right with <Scrub value={v} min={40} max={200} step={5} px={9} label="The speed of the bump, in hundredths of 1/√(ε₀μ₀)" show={(n) => dec(n / 100)} on={(n) => put({ v: n, at })} /> times the speed 1/√(ε₀μ₀). Each of the two laws says how high the magnetic bump must be that goes with it.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v === v)} on={(i) => put({ v: GIVEN[i].v, at })} label="A speed" />
      <div className="duo">
        <svg viewBox="0 0 460 390" className="art art--square" role="img" aria-label={`An electric bump of the height 1. The third law asks for a magnetic bump of the height ${dec(third)}, the fourth for ${dec(fourth)}.`}>
          <text x={L} y={24} style={{ textAnchor: "start" }}>
            electric
          </text>
          <path className="axis" d={`M${L} 110H${L + W}`} />
          <path className="law" d={shape(way, 110, TALL)} />
          <text x={L} y={160} style={{ textAnchor: "start" }}>
            magnetic, times c
          </text>
          <path className="axis" d={`M${L} 350H${L + W}`} />
          <path className="beside" style={{ strokeWidth: 3 }} d={shape(way, 350, TALL * third)} />
          <path className="law" style={{ strokeDasharray: "9 7" }} d={shape(way, 350, TALL * fourth)} />
          <text x={L} y={380} style={{ textAnchor: "start" }}>
            line: the third law, dashed: the fourth
          </text>
        </svg>
        <div>
          <label className="zoom">
            Time
            <input type="range" min={0} max={100} value={at} aria-valuetext={`${at} percent of the time shown`} onChange={(e) => put({ v, at: Number(e.target.value) })} />
          </label>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
            <p className="big">{same ? "The two laws agree. This bump can run." : "The two laws ask for different things. Such a bump does not exist."}</p>
            <p>
              The third law asks for a magnetic bump of the height {dec(third)}, and the fourth for {dec(fourth)}, if the electric one has the height 1.
            </p>
            <p>{same ? "It runs with the speed c, and it may have any shape and any height." : v < 100 ? "It is too slow. A slow bump of E needs a strong B to go with it, but a slow change of E gives only a weak one." : "It is too fast. A fast bump of E needs only a weak B to go with it, but a fast change of E gives a strong one."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
