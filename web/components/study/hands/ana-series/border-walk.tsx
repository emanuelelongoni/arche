"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { fate, partial, point } from "./border";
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
  // The window shows the first steps and all that stays near.
  const near = sums.filter((q) => Math.hypot(...q) < 3.2);
  const [xs, ys] = [0, 1].map((c) => near.map((q) => q[c]));
  const span = Math.max(0.5, Math.max(...xs) - Math.min(...xs), Math.max(...ys) - Math.min(...ys)) * 1.12;
  const mid = [xs, ys].map((c) => (Math.max(...c) + Math.min(...c)) / 2);
  const P = ([x, y]: [number, number]) => `${(C + clamp((x - mid[0]) / span, -3, 3) * 420).toFixed(1)} ${(C - clamp((y - mid[1]) / span, -3, 3) * 420).toFixed(1)}`;
  const big = { all: "It converges absolutely.", signs: "It has a value, but only because the steps turn.", none: "No value: the terms grow beyond every bound.", away: "No value: it walks away for ever.", round: "No value: it goes round and round." }[what];
  return (
    <>
      <p>Pull <i>z</i> about, also along the border. On the right you see the partial sums, one after the other.</p>
      <Choose names={[<>Σ <i>z</i><sup><i>n</i></sup></>, <>Σ <i>z</i><sup><i>n</i></sup>/<i>n</i></>, <>Σ <i>z</i><sup><i>n</i></sup>/<i>n</i>²</>]} at={p} on={setP} label="The series" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The circle and the point z">
          <path className="axis" d={`M20 ${C}H440M${C} 20V440`} />
          <circle className={r === 100 ? "border-rim border-rim-on" : "border-rim"} cx={C} cy={C} r={U} />
          <text x={C + U + 8} y={C + 28}>1</text>
          <Grip svg={svg} x={C + z[0] * U} y={C - z[1] * U} now={a} min={0} max={355} says={`size ${dec(r / 100, 2)}, angle ${a} degrees`} kind="b" label="The point z" move={(x, y) => put((Math.hypot(x - C, C - y) / U) * 100, (Math.atan2(C - y, x - C) * 180) / Math.PI)} nudge={(d, up) => (up ? put(r + 5 * d, a) : put(r, a + 5 * d))} />
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The walk of the partial sums">
          <clipPath id="border-view"><rect x={5} y={5} width={450} height={450} /></clipPath>
          <g clipPath="url(#border-view)">
            <path className="hop hop-a" d={`M${sums.map((q) => P(q)).join("L")}`} />
            {sums.slice(1, 40).map((q, i) => {
              const [x, y] = P(q).split(" ");
              return <circle key={i} className="dot-a" cx={x} cy={y} r={3} />;
            })}
          </g>
          <circle className="dot-b" cx={P([0, 0]).split(" ")[0]} cy={P([0, 0]).split(" ")[1]} r={6} />
        </svg>
      </div>
      <p className="cap">Left the circle with the radius 1. Right the walk from 0 (the ring), drawn as large as fits.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          The size of <i>z</i> is {dec(r / 100, 2)}, and its angle is {a}°. {r === 100 ? "You are on the border." : r < 100 ? "You are inside." : "You are outside."}
        </p>
        <p className="big">{big}</p>
        <p>
          {what === "signs"
            ? "The steps have the lengths 1, ½, ⅓, …, and these pass every bound. But the directions go round, and the walk winds up."
            : what === "round"
              ? "All steps have the length 1. Go inwards a little, and the walk arrives."
              : what === "away"
                ? "All steps point in the same direction. Turn z by a few degrees and look again."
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
