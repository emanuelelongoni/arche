"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { places } from "./waves";
import "./near-wall.css";

const WIDTHS = [1, 0.1, 0.02];
const NAMES = ["up to 1", "up to 0.1", "up to 0.02"];
const [L, R, MID, H] = [70, 620, 150, 110];
const Y = (y: number) => MID - H * y;

/** The curve y = sin(1/x) in a window that begins at the wall: every height occurs, however narrow the window is. */
export default function NearWall() {
  const [y, set] = useState(0.5);
  const [w, zoom] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const a = WIDTHS[w];
  const X = (x: number) => L + ((R - L) * x) / a;
  // Left of this place two strokes are nearer to each other than three units.
  const thick = Math.sqrt((3 * a) / (Math.PI * (R - L)));
  const steps = 1400;
  let d = "";
  for (let i = 0; i <= steps; i++) {
    const t = 1 / a + ((1 / thick - 1 / a) * i) / steps;
    d += `${i ? "L" : "M"}${X(1 / t).toFixed(1)} ${Y(Math.sin(t)).toFixed(1)}`;
  }
  const found = places(y, a, 40);
  const digits = [2, 4, 5][w];
  const move = (v: number) => set(clamp(Math.round(v * 20) / 20, -1, 1));
  return (
    <>
      <p>Pull the point along the wall, and then look at a smaller stretch beside it.</p>
      <Choose names={NAMES} at={w} on={zoom} label="How much of the curve is shown" />
      <svg ref={svg} viewBox="0 0 640 300" className="art near" role="group" aria-label="The curve beside the wall">
        <rect className="blur" x={L} y={Y(1)} width={X(thick) - L} height={2 * H} />
        <path className="wave" d={d} />
        <path className="guide" d={`M${L} ${Y(y)}H${R}`} />
        <path className="wall" d={`M${L} ${Y(1)}V${Y(-1)}`} />
        {found.map((x) => X(x) > X(thick) && <circle key={x} className="hit-at" cx={X(x)} cy={Y(y)} r={4.5} />)}
        <Grip svg={svg} x={L} y={Y(y)} now={y} min={-1} max={1} kind="a" label="A point of the wall" move={(_, v) => move((MID - v) / H)} nudge={(k) => move(y + k * 0.05)} />
        <text x={L} y={Y(-1) + 32}>
          0
        </text>
        <text x={R} y={Y(-1) + 32}>
          {a}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.4em" } as React.CSSProperties}>
        <p className="big">Your height is {dec(y)}, and the curve has it again and again.</p>
        <p>
          From the right, first at about x = {found.slice(0, 3).map((x) => x.toFixed(digits + 1)).join(", then ")}, and so on without end. In the pale strip the strokes are too close to be drawn.
        </p>
      </div>
    </>
  );
}
