"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { chance } from "./mass";

const ALL = 1000;

/** A thousand random points in a round field. The distance from the centre is a power of an even choice. */
export default function Field() {
  const [p, setP] = useState(1);
  const [seed, setSeed] = useState(1);
  const u = chance(seed);
  const points = Array.from({ length: ALL }, () => [u() ** p, 2 * Math.PI * u()]);
  const inside = points.filter(([r]) => r < 0.5).length;
  const want = 0.5 ** (1 / p);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label={`A round field with ${ALL} points, ${inside} of them in the inner disc`}>
          <circle className="rl-wash" cx={235} cy={235} r={112} />
          <circle className="rl-thin" fill="none" cx={235} cy={235} r={224} />
          <path className="rl-a" style={{ strokeWidth: 4, strokeLinecap: "round" }} d={points.map(([r, t]) => `M${round(235 + 224 * r * Math.cos(t))} ${round(235 - 224 * r * Math.sin(t))}h.01`).join("")} />
        </svg>
        <Said tall="13em">
          <p>
            The distance is <i>U</i> to the power <Scrub value={p} min={0.1} max={2} step={0.1} label="The power" show={(v) => v.toFixed(1)} on={(v) => setP(Number(v.toFixed(1)))} />, with an even choice <i>U</i> between 0 and 1.
          </p>
          <p className="big">{inside} of {ALL} points lie in the inner disc.</p>
          <p>
            On average it is {Math.round(ALL * want)}. The disc has a quarter of the area. {p === 0.5 ? "The field is filled evenly." : p > 0.5 ? "The middle is crowded." : "The middle is too empty."}
          </p>
          <p className="hands__acts">
            <Act on={() => setSeed(seed + 1)}>Choose again</Act>
          </p>
        </Said>
      </div>
      <p className="lab">The shaded disc has half the radius of the field.</p>
    </>
  );
}
