"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { next, off } from "./waves";
import { ZEROS } from "./zeros";

const END = 19 * Math.LN10; // the time at which the tables end
const R = 52;
const TURN = 2 * Math.PI;
const NAMES = ["", "one", "two", "three", "four", "five", "six", "seven"];

/** x = e^u as a power of ten, rounded. */
const size = (u: number) => (u < 9 ? `about ${Math.round(Math.exp(u))}` : `about 10 to the power ${Math.round(u / Math.LN10)}`);

/** The reader waits until the first k waves have all come back to nearly their first position. */
export default function Again() {
  const [k, choose] = useState(3);
  const [u, set] = useState(1);
  const turns = ZEROS.slice(0, 7).map((g) => off(g, u));
  const home = turns.slice(0, k).filter((t) => Math.abs(t) <= 0.1 + 1e-9).length;
  const back = home === k && u >= 0.3;
  return (
    <>
      <p>
        At the time <i>u</i> = <Scrub value={u} min={0} max={5000} step={0.01} px={3} label="The time u" show={(v) => dec(v)} on={(v) => set(Number(v.toFixed(2)))} /> the first seven waves have turned this far. How many shall come back?
      </p>
      <Choose names={[1, 2, 3, 4, 5, 6, 7]} at={k - 1} on={(i) => choose(i + 1)} label="How many waves shall come back" />
      <svg viewBox="0 0 960 190" className="art" role="img" aria-label={`Seven dials. ${home} of the first ${k} hands are within a tenth of a turn of the top.`}>
        {turns.map((t, i) => {
          const [x, y, a] = [84 + 132 * i, 84, TURN * t];
          const edge = [-0.1, 0.1].map((q) => `${(x + R * Math.sin(TURN * q)).toFixed(1)} ${(y - R * Math.cos(TURN * q)).toFixed(1)}`);
          return (
            <g key={i} style={{ opacity: i < k ? 1 : 0.3 }}>
              <path d={`M${x} ${y}L${edge[0]}A${R} ${R} 0 0 1 ${edge[1]}Z`} style={{ fill: "var(--moss-soft)" }} />
              <circle cx={x} cy={y} r={R} className="axis" style={{ fill: "none" }} />
              <path d={`M${x} ${y}L${(x + R * Math.sin(a)).toFixed(1)} ${(y - R * Math.cos(a)).toFixed(1)}`} className="hop hop-a" style={{ strokeWidth: 4 }} />
              <text x={x} y={172}>
                {dec(ZEROS[i], 1)}
              </text>
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {u < 0.3 ? "This is the start. All waves are still near their first position." : back ? `${k === 1 ? "The first wave is" : `The first ${NAMES[k]} are`} back, within a tenth of a turn.` : `${home} of ${k} ${home === 1 ? "is" : "are"} back.`}
        </p>
        <p>
          The time {dec(u)} belongs to an <i>x</i> of {size(u)}. {u > END ? "No table reaches so far: they end at the time 43.7." : "The tables end at the time 43.7."}
        </p>
      </div>
      <p className="hands__acts">
        <button
          type="button"
          className="drill__link"
          onClick={() => {
            const w = next(k, 0.3);
            if (w) set((w[0] + w[1]) / 2);
          }}
        >
          Wait for the first return
        </button>
        <button type="button" className="drill__link" onClick={() => set(0)}>
          Back to the start
        </button>
      </p>
    </>
  );
}

