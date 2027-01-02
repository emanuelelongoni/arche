"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { PLACES, WEIGHTS, total } from "./far";
import "./weights.css";

const [L, STEP] = [50, 54];

/** Two lists of digits. The weights of the places at which they differ are added up. */
export default function Weights() {
  const [w, setW] = useState(0);
  const [y, setY] = useState<boolean[]>(Array.from({ length: PLACES }, (_, i) => i > 2));
  const flip = (i: number) => setY(y.map((v, j) => (j === i ? !v : v)));
  const sum = total(w, y);
  const { rest, at } = WEIGHTS[w];
  const whole = w === 0 ? 1 : w === 1 ? Math.PI ** 2 / 6 : PLACES;
  let left = 0;
  return (
    <>
      <p>The upper list has only zeros. Press the digits of the lower one. Each place at which the lists differ adds its weight to the sum.</p>
      <Choose names={WEIGHTS.map((v) => v.name)} at={w} on={setW} label="The weights" />
      <svg viewBox="0 0 640 250" className="art weights" role="group" aria-label="Two lists of digits and the sum of the weights">
        {y.map((v, i) => (
          <g key={i}>
            <text x={L + STEP * i + 20} y={40} textAnchor="middle">
              0
            </text>
            <g className={v ? "digit is-one" : "digit"} role="button" tabIndex={0} aria-pressed={v} aria-label={`Digit at place ${i + 1}: ${v ? 1 : 0}`} onClick={() => flip(i)} onKeyDown={(e) => (e.key === " " || e.key === "Enter") && (e.preventDefault(), flip(i))}>
              <rect x={L + STEP * i} y={62} width={40} height={48} rx={8} />
              <text x={L + STEP * i + 20} y={93} textAnchor="middle">
                {v ? 1 : 0}
              </text>
            </g>
          </g>
        ))}
        <text x={L + STEP * PLACES + 8} y={93}>
          …
        </text>
        <rect className="room" x={L} y={160} width={540} height={34} />
        {y.map((v, i) => {
          if (!v) return null;
          const width = (540 * at(i + 1)) / whole;
          left += width;
          return <rect key={i} className="share" x={L + left - width} y={160} width={width} height={34} />;
        })}
        <text x={L} y={222}>
          0
        </text>
        <text x={L + 540} y={222} textAnchor="end">
          {w === 0 ? "1" : w === 1 ? "π²/6" : "10, and no end"}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">The first {PLACES} places give about {dec(sum, 3)}.</p>
        <p>{rest === Infinity ? "All later places could still add as much as one likes. For two lists that differ everywhere the sum is infinite, so these weights give no distance." : `All later places together can add at most a number that is about ${dec(rest, 3)}. To be near means to agree at the first places.`}</p>
      </div>
    </>
  );
}
