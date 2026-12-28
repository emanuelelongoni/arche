"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { GRAINS, dense, within } from "./seed";
import "./own-field.css";

const GIVEN = [
  { name: "the distance s", c: 1 },
  { name: "the root of s", c: 0.5 },
  { name: "the square of s", c: 2 },
  { name: "the fourth root", c: 0.25 },
];
const R = 180;

/** The reader chooses the power of s that is taken as the distance, and sees the field. */
export default function OwnField() {
  const [c, setC] = useState(0.75);
  const half = within(0.5, c);
  const inner = GRAINS.filter(([s]) => s ** c <= 0.5).length;
  return (
    <>
      <p>
        Choose s evenly between 0 and 1, and sow the grain at the distance s
        <sup>
          <Scrub value={c} min={0.1} max={3} step={0.05} px={9} label="The power of s" show={(v) => dec(v)} on={(v) => setC(Math.round(v * 100) / 100)} />
        </sup>{" "}
        from the centre.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c === c)} on={(i) => setC(GIVEN[i].c)} label="A distance to begin with" />
      <div className="duo">
        <svg viewBox="0 0 400 380" className="art art--square" role="img" aria-label={`700 grains, ${inner} of them in the inner circle`}>
          <circle className="soil" cx={200} cy={190} r={R} />
          <g className="seeds">
            {GRAINS.map(([s, turn], i) => (
              <circle key={i} cx={(200 + R * s ** c * Math.cos(turn)).toFixed(1)} cy={(190 - R * s ** c * Math.sin(turn)).toFixed(1)} r={2.1} />
            ))}
          </g>
          <circle className="goal" cx={200} cy={190} r={R / 2} strokeDasharray="6 5" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14.5em", "--say-narrow": "14.5em" } as React.CSSProperties}>
          <p className="big">{c === 0.5 ? "An even field." : c > 0.5 ? "Crowded in the middle." : "Thin in the middle."}</p>
          <p>
            The inner circle has a quarter of the area. A grain falls into it with the chance {dec(half, 3)}, and here {inner} of 700 did.
          </p>
          <p>
            {c === 0.5
              ? "The density is the same at every point."
              : `Compared with an even field, the density is ${dec(dense(0.5, c))} times as large at the distance ½, and ${dense(0.1, c) < 0.005 ? "less than 0.01" : dec(dense(0.1, c))} times at the distance ⅒. ${c > 0.5 ? "Towards the centre it grows without bound." : "Towards the centre it goes to 0."}`}
          </p>
        </div>
      </div>
    </>
  );
}
