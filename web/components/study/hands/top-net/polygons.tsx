"use client";

import { useRef, useState, type MouseEvent } from "react";
import { place } from "../kit";
import { dec } from "../numbers";
import { TURN, above, halve, length } from "./polygon";
import "./polygons.css";

const [C, R] = [200, 170];
const P = (t: number) => [C + R * Math.cos(TURN * t), C - R * Math.sin(TURN * t)].map((v) => v.toFixed(1));
const FIRST = [0.08, 0.3, 0.72];
const MOST = 200;

/** The reader puts points on a circle of radius 1. Any polygon may be a stage, and more points make a later one. */
export default function Polygons() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, put] = useState(FIRST);
  const l = length(at);
  const cap = above(at);
  const sorted = [...at].sort((a, b) => a - b);
  const press = (e: MouseEvent) => {
    const p = place(svg.current!, e);
    const t = Math.round(((Math.atan2(C - p.y, p.x - C) / TURN + 1) % 1) * 360) / 360 % 1;
    if (at.length < MOST && !at.some((s) => Math.abs(s - t) < 1e-9)) put([...at, t]);
  };
  const more = (only: boolean) => {
    // The first time the two ends of the upper half are put in as well, so that all that follows can lie above.
    const next = halve(only ? [...new Set([...at, 0, 0.5])] : at, only);
    if (next.length <= MOST) put(next);
  };
  const spent = cap - l < 0.005;
  return (
    <>
      <p>The circle has the radius 1. Press it to put in a point.</p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 400 400" className="art art--square" role="img" aria-label={`A polygon with ${at.length} corners`} onClick={press} style={{ cursor: "pointer" }}>
          <circle className="polygon__round" cx={C} cy={C} r={R} />
          <circle className="hit" cx={C} cy={C} r={R + 28} />
          <path className="polygon" d={`M${sorted.map((t) => P(t).join(" ")).join("L")}Z`} />
          {at.length <= 60 && sorted.map((t) => <circle key={t} cx={P(t)[0]} cy={P(t)[1]} r={5} className="dot-a" />)}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
            <p className="lab">stage with {at.length} points</p>
            <p className="big">The polygon has the length {dec(l, 3)}.</p>
            <p>
              Every later stage lies between this and {dec(TURN, 3)}…, the length of the circle. So from here on all lengths differ by less than {dec(Math.ceil((TURN - l) * 1000) / 1000, 3)}.
            </p>
            <p>
              {TURN - l < 0.03
                ? "Now the points stand close together all round, and this length is nearly that of the circle."
                : spent
                  ? `Whoever goes on above only will never pass ${dec(cap, 3)}. It is the points below that are missing.`
                  : `Whoever puts all further points on the upper half stays below ${dec(cap, 3)}.`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={2 * at.length > MOST} onClick={() => more(false)}>
              Halve every arc
            </button>
            <button type="button" className="btn btn--primary" disabled={2 * at.length > MOST} onClick={() => more(true)}>
              Only above
            </button>
            <button type="button" className="drill__link" onClick={() => put(FIRST)}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
