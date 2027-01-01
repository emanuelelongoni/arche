"use client";

import { useState } from "react";
import { neighbours } from "./squares";
import "./squares.css";

const R = 75;
const U = 4;
const RINGS = neighbours(R * R);
const LAST = RINGS.length - 1;
const START = RINGS.findIndex((g) => g.from === 1493);
const area = (i: number) => Math.PI * (RINGS[i].to - RINGS[i].from);
const width = (i: number) => Math.sqrt(RINGS[i].to) - Math.sqrt(RINGS[i].from);

let sheet = "";
for (let x = 0; x <= R; x++) for (let y = 0; x * x + y * y <= R * R; y++) sheet += `M${x * U} ${-y * U}h0`;
const arc = (s: number) => {
  const r = (Math.sqrt(s) * U).toFixed(2);
  return { r, there: `M${r} 0A${r} ${r} 0 0 0 0 -${r}`, back: `L0 -${r}A${r} ${r} 0 0 1 ${r} 0Z` };
};
const on = (s: number) => {
  const out: [number, number][] = [];
  for (let x = 0; x * x <= s; x++) if (Number.isInteger(Math.sqrt(s - x * x))) out.push([x, Math.sqrt(s - x * x)]);
  return out;
};

/** A quarter of the squared paper. The reader opens the compass and sees from which crossing to which the ring is empty. */
export default function Ring() {
  const [i, setI] = useState(START);
  /** All rings from the first to the last of these have been swept by the circle. */
  const [swept, setSwept] = useState([START, START]);
  const go = (k: number) => {
    setSwept(([a, b]) => [Math.min(a, k), Math.max(b, k)]);
    setI(k);
  };
  const { from, to } = RINGS[i];
  let best = swept[0];
  for (let k = swept[0]; k <= swept[1]; k++) if (RINGS[k].to - RINGS[k].from > RINGS[best].to - RINGS[best].from) best = k;
  const seen = RINGS.slice(swept[0], swept[1] + 1);
  const bars = (top: (g: { from: number; to: number }) => number) => seen.map((g) => `M${(Math.sqrt(g.from) * U).toFixed(1)} 0v${-top(g).toFixed(1)}`).join("");
  const here = `M${(Math.sqrt(from) * U).toFixed(1)} 9V0`;
  const high = (to - from) * 1.9;
  const wide = (Math.sqrt(to) - Math.sqrt(from)) * 38;
  return (
    <div className="duo">
      <svg viewBox={`-6 ${-R * U - 6} ${R * U + 12} ${R * U + 12}`} className="art sq__sheet" role="img" aria-label={`A quarter of the sheet with the empty ring between the circles with the radii √${from} and √${to}`}>
        <path d={sheet} className="sq__dots" style={{ strokeWidth: 1.1 }} />
        <path d={arc(from).there + arc(to).back} className="sq__empty" />
        {[...on(from), ...on(to)].map(([x, y]) => (
          <circle key={`${x} ${y}`} cx={x * U} cy={-y * U} r={2.4} className="sq__now" />
        ))}
      </svg>
      <div className="duo__say" style={{ "--say": "23em" } as React.CSSProperties}>
        <p>A quarter of the sheet. Open the compass:</p>
        <input type="range" min={0} max={LAST} value={i} onChange={(e) => go(+e.target.value)} aria-label="Opening of the compass" aria-valuetext={`radius √${from}`} className="sq__open" />
        <p className="sq__one">
          <button type="button" disabled={i === 0} onClick={() => go(i - 1)}>
            one ring back
          </button>{" "}
          <button type="button" disabled={i === LAST} onClick={() => go(i + 1)}>
            one ring on
          </button>
        </p>
        <p aria-live="polite">
          Between the radii √{from} and √{to} the circle meets nothing. The whole ring covers as much as <b>{area(i).toFixed(1)}</b> squares. It is <b>{width(i).toFixed(3)}</b> wide.
        </p>
        <svg viewBox={`-2 -46 ${R * U + 4} 110`} className="art" role="img" aria-label="Area and width of each ring that the circle has swept, against its radius">
          <path d={bars((g) => (g.to - g.from) * 1.9)} className="sq__bars" />
          <path d={`${here}v${-high}`} className="sq__mark" />
          <g transform="translate(0 52)">
            <path d={bars((g) => (Math.sqrt(g.to) - Math.sqrt(g.from)) * 38)} className="sq__bars" />
            <path d={`${here}v${-wide}`} className="sq__mark" />
          </g>
        </svg>
        <p className="sq__note">The rings that you have swept: above their areas, below their widths.</p>
        <p>
          {swept[0] === swept[1] ? "Is there a larger one on this sheet?" : `The largest of them covers ${area(best).toFixed(1)} squares. `}
          {best !== i && (
            <button type="button" className="sq__to" onClick={() => go(best)}>
              go there
            </button>
          )}
        </p>
      </div>
    </div>
  );
}
