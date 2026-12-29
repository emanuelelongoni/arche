"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { TURN, angles, area } from "./weights";
import "./inequalities.css";

const GIVEN = [
  { name: "seven corners", at: [0, 250, 700, 1000, 1500, 1900, 2150] },
  { name: "all in one half", at: [0, 200, 350, 500, 700, 850, 1100] },
  { name: "regular", at: [0, 360, 720, 1080, 1440, 1800, 2160] },
  { name: "three corners", at: [0, 900, 1500] },
];
const STEP = 5;
const APART = 40;
const [CX, CY, R] = [230, 128, 108];
const [L, WIDE, MID, HIGH] = [30, 400, 372, 74];
const X = (t: number) => L + (t / (2 * Math.PI)) * WIDE;
const Y = (v: number) => MID - v * HIGH;
const turn = (c: number) => ((c / TURN) * 2 - 0.5) * Math.PI;
const corner = (c: number) => [CX + R * Math.cos(turn(c)), CY + R * Math.sin(turn(c))].map((v) => Number(v.toFixed(1)));

/** A polygon in a circle, and its angles at the centre as beads on the sine curve. */
export default function OwnPolygon() {
  const [at, setAt] = useState(GIVEN[0].at);
  const svg = useRef<SVGSVGElement>(null);
  const n = at.length;
  const ts = angles(at);
  const mean = (2 * Math.PI) / n;
  const most = (n / 2) * Math.sin(mean);
  const now = area(ts);
  const regular = at.every((c, i) => c - at[0] === (i * TURN) / n);
  const large = ts.some((t) => t > Math.PI + 1e-9);
  const line = (t: number) => Math.sin(mean) + Math.cos(mean) * (t - mean);
  const above = ts.some((t) => Math.sin(t) > line(t) + 1e-9);
  const put = (i: number, c: number) => {
    const low = (i ? at[i - 1] : at[n - 1] - TURN) + APART;
    const high = (i < n - 1 ? at[i + 1] : at[0] + TURN) - APART;
    // The turn that is nearest to where the corner is now.
    const near = c + Math.round((at[i] - c) / TURN) * TURN;
    setAt(at.map((v, k) => (k === i ? clamp(Math.round(near / STEP) * STEP, low, high) : v)));
  };
  const sine = Array.from({ length: 101 }, (_, i) => (i / 100) * 2 * Math.PI).map((t) => `${X(t).toFixed(1)} ${Y(Math.sin(t)).toFixed(1)}`);
  // As far as the tangent stays inside the drawing.
  const end = Math.cos(mean) > 1e-9 ? Math.min(2 * Math.PI, mean + (1.5 - Math.sin(mean)) / Math.cos(mean)) : 2 * Math.PI;
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.at.length === n && g.at.every((v, i) => v === at[i]))} on={(i) => setAt(GIVEN[i].at)} label="Corners to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 480" className="art art--square" role="group" aria-label={`A polygon with ${n} corners on a circle, and below it its angles at the centre on the curve of the sine`}>
          <circle cx={CX} cy={CY} r={R} fill="none" className="ai-pale" />
          <path className="ai-wash" d={`M${at.map((c) => corner(c).join(" ")).join("L")}Z`} />
          <path className="guide" d={at.map((c) => `M${CX} ${CY}L${corner(c).join(" ")}`).join("")} />
          <path className="ai-line" d={`M${at.map((c) => corner(c).join(" ")).join("L")}Z`} />
          {at.map((c, i) => (
            <Grip key={`${n}-${i}`} svg={svg} x={corner(c)[0]} y={corner(c)[1]} now={((c % TURN) + TURN) % TURN} min={0} max={TURN - 1} says={`${dec((((((c % TURN) + TURN) % TURN) / TURN) * 360), 0)} degrees`} kind="a" label={`Corner ${i + 1}`} move={(x, y) => put(i, ((Math.atan2(y - CY, x - CX) / Math.PI + 0.5) / 2) * TURN)} nudge={(d) => put(i, c + d * STEP)} />
          ))}
          <path className="axis" d={`M${L} ${MID}H${L + WIDE}`} />
          <path className="ai-line" d={`M${sine.join("L")}`} />
          <path className="ai-other" d={`M${X(0)} ${Y(line(0)).toFixed(1)}L${X(end).toFixed(1)} ${Y(line(end)).toFixed(1)}`} />
          {ts.map((t, i) => (
            <circle key={i} cx={X(t).toFixed(1)} cy={Y(Math.sin(t)).toFixed(1)} r={6} className="ai-full" />
          ))}
          <text x={X(Math.PI)} y={MID + 24}>
            π
          </text>
          <text x={X(2 * Math.PI)} y={MID + 24}>
            2π
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">The area is about {dec(now)}.</p>
          <p>
            {regular ? "All angles are equal, and all beads are at one place, where the line touches." : `The regular polygon with ${n} corners has about ${dec(most)}.`}
          </p>
          <p>
            {large ? "One angle is larger than π, and the centre is outside. " : ""}
            {above ? "This bead is above the line, so here the line proves nothing." : large ? "Even this bead is below the line." : ""}
          </p>
        </div>
      </div>
    </>
  );
}
