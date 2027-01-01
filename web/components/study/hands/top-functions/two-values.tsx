"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { PAIRS, apart } from "./coordinates";
import "./two-values.css";

const [L, W, Y] = [50, 540, 300];
const X = (t: number) => L + (W * t) / (2 * Math.PI);
const END = 6.28;
const P = ([a, b]: [number, number]) => [320 + 105 * a, 135 - 105 * b];

/** A stretch without its right end, and its image in the plane under two functions. */
export default function TwoValues() {
  const [pair, setPair] = useState(0);
  const [t, setT] = useState(2);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setT(clamp(Math.round(v * 50) / 50, 0, END));
  const path = Array.from({ length: 316 }, (_, i) => P(PAIRS[pair].at(Math.min(i / 50, 2 * Math.PI))).map((v) => v.toFixed(1)).join(" ")).join("L");
  const [zx, zy] = P(PAIRS[pair].at(0));
  const [px, py] = P(PAIRS[pair].at(t));
  const d = apart(pair, 0, t);
  const same = t > 0 && d < 0.02;
  return (
    <>
      <p>The points of a stretch get two functions as coordinates. The stretch contains 0 and stops short of 2π. Pull the ring to move t. When does its image come near to the image of 0?{pair === 1 ? " The half-circle lacks its end (−1, 0)." : ""}</p>
      <Choose names={PAIRS.map((p) => p.name)} at={pair} on={setPair} label="Two functions" />
      <svg ref={svg} viewBox="0 0 640 340" className="art two-values" role="group" aria-label="A stretch, and its image in the plane">
        <path className="guide" d="M190 135H450M320 15V255" />
        <path className="image" d={`M${path}`} />
        <circle className="zero" cx={zx} cy={zy} r="8" />
        <circle className="moving" cx={px} cy={py} r="8" />
        {pair === 1 && <circle className="hole" cx={P([-1, 0])[0]} cy={P([-1, 0])[1]} r="5" />}
        <path className="image" d={`M${L} ${Y}H${L + W}`} />
        <text x={L} y={Y + 32} textAnchor="middle">
          0
        </text>
        <text x={L + W} y={Y + 32} textAnchor="middle">
          2π
        </text>
        <Grip svg={svg} x={X(t)} y={Y} now={Math.round(t * 50)} min={0} max={314} says={dec(t)} kind="b" label="The point t" move={(x) => move(((x - L) * 2 * Math.PI) / W)} nudge={(k) => move(t + k * 0.1)} />
        {/* over the ring and small enough for it, so that one always sees which end belongs to the stretch */}
        <circle className="zero" cx={L} cy={Y} r="4.5" pointerEvents="none" />
        <circle className="hole" cx={L + W} cy={Y} r="4.5" pointerEvents="none" />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.4em" } as React.CSSProperties}>
        <p className="big">
          Distance from 0 on the stretch {dec(t)}, distance of the images {d > 0 && d < 0.01 ? "positive, but less than 0.01" : dec(d)}
        </p>
        <p>{t < 0.8 ? "Both points are near to each other." : same && pair === 2 && t < 4 ? "The images are very near. At t = π itself both functions are 0, as at t = 0. They do not even tell these two points apart." : d < 0.35 ? "The images are near, and the points are far from each other." : pair === 1 && t > 5.9 ? "The image comes near to the point (−1, 0), but it never gets there. The two values tell the point from 0 clearly." : "Here the two values tell the point from 0 clearly."}</p>
      </div>
    </>
  );
}
