"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { MAPS, image, nearest, turns } from "./leash";
import "./dog.css";

const [L, W, Y] = [60, 520, 350];
/** The small circle in which the place around 0 is seen enlarged, and how far from 0 the image is drawn there. */
const [LX, LY, LR, GAP] = [598, 52, 34, 14];

/** The image of a circle under a function, and how often it turns around 0. */
export default function Dog() {
  const [m, setM] = useState(0);
  const [r, setR] = useState(1.5);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setR(clamp(Math.round(v * 20) / 20, 0, 2));
  const pts = image(m, r);
  const n = r === 0 && m === 1 ? null : turns(pts);
  const size = Math.max(1, ...pts.map(([a, b]) => Math.max(Math.abs(a), Math.abs(b))));
  const P = ([a, b]: [number, number]) => `${(430 + (135 * a) / size).toFixed(1)} ${(155 - (135 * b) / size).toFixed(1)}`;
  // The nearest that the image comes to 0, also between the points that are drawn.
  const near = nearest(m, r);
  const gap = (135 * near) / size;
  // If the line of the image would nearly cover 0, this place is drawn once more, enlarged.
  const lens = n !== null && gap < 6;
  let detail = "";
  if (lens) {
    let open = false;
    for (let k = 0; k <= pts.length; k++) {
      const [a, b] = pts[k % pts.length].map((c) => (c * GAP) / near);
      const inside = Math.hypot(a, b) < 8 * LR;
      if (inside) detail += `${open ? "L" : "M"}${(LX + a).toFixed(2)} ${(LY - b).toFixed(2)}`;
      open = inside;
    }
  }
  const names = MAPS.map((x) => x.name);
  return (
    <>
      <p>On the left z runs around a circle. On the right you see the way of its image. The two grey lines cross at 0. If the image comes very near to 0, a small circle at the top shows this place enlarged. The words below tell whether the image passes through 0. Pull the radius down to 0.</p>
      <Choose names={names} at={m} on={setM} label="The function" />
      <svg ref={svg} viewBox="0 0 640 390" className="art dog" role="group" aria-label="A circle and its image">
        <path className="guide" d={`M20 155H270M145 30V280M290 155H570M430 15V295M${L} ${Y}H${L + W}`} />
        <circle className="walk" cx={145} cy={155} r={60 * r} />
        <path className="image" d={`M${pts.filter((_, k) => k % 6 === 0).map(P).join("L")}Z`} />
        {r === 0 && <circle className="tree" cx={P(pts[0]).split(" ")[0]} cy={P(pts[0]).split(" ")[1]} r="5" />}
        {n !== null && !lens && <circle className="tree" cx={430} cy={155} r={Math.min(7, 0.4 * gap).toFixed(2)} />}
        {lens && (
          <>
            <clipPath id="dog-lens">
              <circle cx={LX} cy={LY} r={LR} />
            </clipPath>
            <circle className="guide" cx={LX} cy={LY} r={LR} fill="none" />
            <g clipPath="url(#dog-lens)">
              <path className="image" d={detail} />
            </g>
            <circle className="tree" cx={LX} cy={LY} r="4" />
          </>
        )}
        {[0, 1, 2].map((k) => (
          <text key={k} x={L + (W * k) / 2} y={Y + 32} textAnchor="middle">
            {k}
          </text>
        ))}
        <Grip svg={svg} x={L + (W * r) / 2} y={Y} now={Math.round(r * 20)} min={0} max={40} says={dec(r)} kind="b" label="The radius" move={(x) => move(((x - L) * 2) / W)} nudge={(d) => move(r + d * 0.05)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">
          Radius {dec(r)}: {n === null ? "the image passes through 0" : `the image turns ${n === 1 ? "once" : `${dec(n, 0)} times`} around 0`}.{n === null ? "" : ` It comes as near to 0 as about ${near.toPrecision(2)}.`}
        </p>
        <p>
          {n === null
            ? "There is a root on this circle, and no number of turns is defined."
            : n === 0
              ? "This number does not force a root inside the circle."
              : "This number is not 0, so there is a root inside the circle."}
        </p>
      </div>
    </>
  );
}
