"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { fate, partial, point, seen, type Z } from "./border";
import "./series.css";

const [C, U] = [230, 170];
const N = 300;

/** The reader takes z to the border of the circle, and the partial sums walk in the plane. */
export default function BorderWalk() {
  const [p, setP] = useState(1);
  const [[r, a], set] = useState([100, 60]);
  const svg = useRef<SVGSVGElement>(null);
  const z = point(r, a);
  const sums = useMemo(() => partial(point(r, a), p, N), [r, a, p]);
  const what = fate(r, a, p);
  const put = (size: number, angle: number) => {
    const s = clamp(Math.round(size / 5) * 5, 0, 115);
    set([s, ((Math.round(angle / 5) * 5) % 360 + 360) % 360]);
  };
  // The scale is set by the points near 0, and never by less than a smallest width.
  const near = sums.filter((q) => Math.hypot(...q) < 3.2);
  const [xs, ys] = [0, 1].map((c) => near.map((q) => q[c]));
  const span = Math.max(0.5, Math.max(...xs) - Math.min(...xs), Math.max(...ys) - Math.min(...ys)) * 1.12;
  const mid = [xs, ys].map((c) => (Math.max(...c) + Math.min(...c)) / 2);
  const P = ([x, y]: Z): Z => [C + ((x - mid[0]) / span) * 420, C - ((y - mid[1]) / span) * 420];
  const at = sums.map(P);
  const inside = ([x, y]: Z) => x > -5 && x < 465 && y > -5 && y < 465;
  const big = { all: "It converges absolutely.", signs: "It has a value, but not absolutely.", none: "No value: the terms grow beyond every bound.", away: "No value: it walks away beyond every bound.", round: "No value: the steps never get shorter." }[what];
  return (
    <>
      <p>Pull <i>z</i> about, also along the border. On the right you see a walk from one partial sum to the next.</p>
      <Choose names={[<>Σ <i>z</i><sup><i>n</i></sup></>, <>Σ <i>z</i><sup><i>n</i></sup>/<i>n</i></>, <>Σ <i>z</i><sup><i>n</i></sup>/<i>n</i>²</>]} at={p} on={setP} label="The series" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The circle and the point z">
          <path className="axis" d={`M20 ${C}H440M${C} 20V440`} />
          <circle className={r === 100 ? "border-rim border-rim-on" : "border-rim"} cx={C} cy={C} r={U} />
          <text x={C + U + 8} y={C + 28}>1</text>
          <Grip svg={svg} x={C + z[0] * U} y={C - z[1] * U} now={a} min={0} max={355} says={r === 0 ? "z is 0" : `size ${dec(r / 100, 2)}, angle ${a} degrees`} kind="b" label="The point z" move={(x, y) => put((Math.hypot(x - C, C - y) / U) * 100, (Math.atan2(C - y, x - C) * 180) / Math.PI)} nudge={(d, up) => (up ? put(r + 5 * d, a) : put(r, a + 5 * d))} />
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The walk of the partial sums">
          <clipPath id="border-view"><rect x={5} y={5} width={450} height={450} /></clipPath>
          <g clipPath="url(#border-view)">
            <path className="hop hop-a" d={seen(at, 0, 460)} />
            {at.slice(1, 40).map((q, i) => (inside(q) ? <circle key={i} className="dot-a" cx={q[0].toFixed(1)} cy={q[1].toFixed(1)} r={3} /> : null))}
          </g>
          <circle className="dot-b" cx={at[0][0].toFixed(1)} cy={at[0][1].toFixed(1)} r={6} />
        </svg>
      </div>
      <p className="cap">Left the circle with the radius 1. Right the first {N} steps of the walk from 0 (the ring), with dots after the first 39. The scale fits the part near 0, and the rest may lie outside of the picture.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          {r === 0 ? <><i>z</i> is 0.</> : <>The size of <i>z</i> is {dec(r / 100, 2)}, and its angle is {a}°.</>} {r === 100 ? "You are on the border." : r < 100 ? "You are inside." : "You are outside."}
        </p>
        <p className="big">{big}</p>
        <p>
          {what === "signs"
            ? "The lengths 1, ½, ⅓, … of the steps add up to more than every bound. But the steps turn, so that the sums of z, z², z³, … stay bounded. And the lengths fall to 0. So the walk arrives."
            : what === "round"
              ? "All steps have the length 1. Go inwards a little, and the walk arrives."
              : what === "away"
                ? "All steps point in the same direction, and their lengths add up to more than every bound. Turn z by a few degrees and look again."
                : what === "none"
                  ? "Outside of the circle all three do the same."
                  : r < 100
                    ? "Inside of the circle all three do the same."
                    : "The lengths of the steps have a finite sum, whatever the directions are."}
        </p>
      </div>
    </>
  );
}
