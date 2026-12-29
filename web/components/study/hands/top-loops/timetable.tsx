"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { changes, place } from "./plan";
import "./timetable.css";

const [X, Y, S] = [50, 300, 260];
const [BX, BY] = [480, 185];
const NAMES = ["α", "β", "γ"];
/** Three loops at one point, each a leaf in its own direction. */
const leaf = (i: number, u: number) => {
  const a = Math.PI * (0.5 + (2 * i) / 3);
  const p = Math.PI * u;
  const r = 125 * Math.sin(p);
  const b = a + 0.8 * (u - 0.5) * 1.2;
  return [BX + r * Math.cos(b), BY - r * Math.sin(b)];
};

/** The square of timetables: at which time is one where on the route? */
export default function Timetable() {
  const [s, setS] = useState(0.4);
  const [t, setT] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const move = (x: number, y: number) => {
    setS(clamp(Math.round(x * 20) / 20, 0, 1));
    setT(clamp(Math.round(y * 20) / 20, 0, 1));
  };
  const Q = (a: number, b: number) => `${X + S * a} ${Y - S * b}`;
  const [a, b] = changes(t);
  const now = place(s, t);
  const [px, py] = leaf(now.loop, now.done);
  const words = `time ${dec(s)}, height ${dec(t)}`;
  return (
    <>
      <p>Pull the point. To the right the time goes on. Upwards the timetable changes, from (αβ)γ to α(βγ).</p>
      <svg ref={svg} viewBox="0 0 640 340" className="art timetable" role="group" aria-label="The square of timetables, and the route">
        <path className="p0" d={`M${Q(0, 0)}L${Q(0.25, 0)}L${Q(0.5, 1)}L${Q(0, 1)}Z`} />
        <path className="p1" d={`M${Q(0.25, 0)}L${Q(0.5, 0)}L${Q(0.75, 1)}L${Q(0.5, 1)}Z`} />
        <path className="p2" d={`M${Q(0.5, 0)}L${Q(1, 0)}L${Q(1, 1)}L${Q(0.75, 1)}Z`} />
        <path className="guide" d={`M${Q(0, t)}L${Q(1, t)}`} />
        {[a / 2, (a + b) / 2, (b + 1) / 2].map((c, i) => (
          <text key={i} x={X + S * c} y={Y - S * t + (t > 0.5 ? 32 : -20)} textAnchor="middle">
            {NAMES[i]}
          </text>
        ))}
        {[0, 1, 2].map((i) => {
          const m = leaf(i, 0.5);
          return (
            <g key={i}>
              <path className={`leaf${i === now.loop ? " on" : ""}`} d={`M${Array.from({ length: 41 }, (_, k) => leaf(i, k / 40).map((c) => c.toFixed(1)).join(" ")).join("L")}`} />
              <text x={BX + (m[0] - BX) * 0.62} y={BY + (m[1] - BY) * 0.62 + 6} textAnchor="middle">
                {NAMES[i]}
              </text>
            </g>
          );
        })}
        <circle className="base" cx={BX} cy={BY} r="6" />
        <circle className="walker" cx={px} cy={py} r="8" />
        <Grip svg={svg} x={X + S * s} y={Y - S * t} now={Math.round(s * 100)} min={0} max={100} says={words} kind="b" label="Time and timetable" move={(x, y) => move((x - X) / S, (Y - y) / S)} nudge={(d, up) => move(s + (up ? 0 : d * 0.05), t + (up ? d * 0.05 : 0))} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          At the time {dec(s)} you have done {dec(now.done)} of {NAMES[now.loop]}
        </p>
        <p>
          The loops change at the times {dec(a, 4).replace(/0+$/, "")} and {dec(b, 4).replace(/0+$/, "")}. {t === 0 ? "This is (αβ)γ." : t === 1 ? "This is α(βγ)." : "The route is the same at every height."}
        </p>
      </div>
    </>
  );
}
