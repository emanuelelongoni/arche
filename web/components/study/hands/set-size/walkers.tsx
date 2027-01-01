"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { bend, height, LOW } from "./weaving";
import "./size.css";

type P = [number, number];
const HOME: P[] = [
  [170, 120],
  [470, 120],
];
const LINE = 268;
const contour = (h: number) => "M" + Array.from({ length: 45 }, (_, i) => `${(h - bend(i * 5)).toFixed(1)} ${i * 5}`).join("L");
const near = (p: P, q: P) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 16;

/** Two walkers who are to change places without ever being equally high. */
export default function Walkers() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, setAt] = useState(HOME);
  const [met, setMet] = useState(false);
  const h = at.map(([x, y]) => height(x, y));
  const go = (i: number, x: number, y: number) => {
    const p: P = [clamp(x, 70, 570), clamp(y, 12, LOW - 10)];
    const next = at.map((q, j) => (j === i ? p : q));
    // Between two positions a walker passes all heights between, so a change of sign is a meeting.
    if ((height(...next[0]) - height(...next[1])) * (h[0] - h[1]) <= 0) setMet(true);
    setAt(next);
  };
  const done = near(at[0], HOME[1]) && near(at[1], HOME[0]);
  return (
    <>
      <svg ref={svg} viewBox="0 0 640 296" className="art walkers" role="group" aria-label="A country with lines of equal height, two walkers, and below it a line with their heights">
        <rect className="weave__board" x="0" y="0" width="640" height={LOW} rx="10" />
        <clipPath id="walkers-land">
          <rect x="0" y="0" width="640" height={LOW} rx="10" />
        </clipPath>
        <g clipPath="url(#walkers-land)">
          {Array.from({ length: 19 }, (_, i) => (
            <path key={i} className="weave__grid" d={contour(-60 + 40 * i)} />
          ))}
          {h.map((v, i) => (
            <path key={i} className={`walkers__own walkers--${"ab"[i]}`} d={contour(v)} />
          ))}
        </g>
        {HOME.map(([x, y], i) => (
          <circle key={i} className={`walkers__home walkers--${"ba"[i]}`} cx={x} cy={y} r="15" />
        ))}
        <path className="weave__mark" d={`M10 ${LINE}H630`} />
        {h.map((v, i) => (
          <g key={i} className={`walkers--${"ab"[i]}`}>
            <path className="walkers__drop" d={`M${v} ${LOW}V${LINE}`} />
            <circle className="walkers__shade" cx={v} cy={LINE} r="7" />
          </g>
        ))}
        {at.map(([x, y], i) => (
          <Grip key={i} svg={svg} x={x} y={y} now={Math.round(h[i])} min={0} max={640} says={`height ${Math.round(h[i])}`} kind={i ? "b" : "a"} label={i ? "The second walker" : "The first walker"} move={(a, b) => go(i, a, b)} nudge={(d, up) => go(i, x + (up ? 0 : 12 * d), y - (up ? 12 * d : 0))} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.4em" } as React.CSSProperties}>
        <p className="big">{done ? "They have changed places." : met ? "They have been equally high." : "Let the two walkers change places."}</p>
        <p>
          {met
            ? "At some moment both stood on one line of equal height. Below, the two points then lay on top of each other. Is there a way without that?"
            : "Each walker is to end in the ring of the other colour. Walk one after the other, in any order and by any ways. They must never be equally high."}
        </p>
      </div>
      <div className="hands__acts">
        <button
          type="button"
          className="drill__link"
          onClick={() => {
            setAt(HOME);
            setMet(false);
          }}
        >
          Begin again
        </button>
      </div>
    </>
  );
}
