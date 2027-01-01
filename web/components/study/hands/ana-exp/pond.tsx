"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { graph, round, Said } from "../ana-shared/plot";
import { doubling, factor, short, type Point } from "./growing";

const [W, H, X0, Y0, SX, SY] = [560, 400, 120, 350, 96, 40];
const X = (x: number) => X0 + x * SX;
const Y = (y: number) => Y0 - y * SY;
const BEGIN: Point[] = [[1, 2], [3, 4], [2, 0.25]];

/** One measurement of a pond that held 1 at the beginning, and the only law of equal factors that fits it. */
export default function Pond() {
  const [[x, y], set] = useState<Point>(BEGIN[0]);
  const svg = useRef<SVGSVGElement>(null);
  const a = factor(x, y);
  const T = doubling(a);
  const put = (u: number, v: number) => {
    const p: Point = [clamp(Math.round(u * 4) / 4, 0.5, 4), clamp(Math.round(v * 4) / 4, 0.25, 8)];
    if (p[0] !== x || p[1] !== y) set(p);
  };
  const exact = (v: number) => Math.abs(v * 100 - Math.round(v * 100)) < 1e-9;
  const span = (v: number) => `${exact(v) ? "" : "nearly "}${short(v)} ${short(v) === "1" ? "day" : "days"}`;
  const spot = [x / 2, 2 * x].filter((u) => a ** u < 8.4 && u <= 4.4);
  return (
    <>
      <p>At the time 0 the lilies cover 1 square metre. You measure once more: pull the ring to your measurement. Only one curve that never turns back obeys the rule and goes through it.</p>
      <Choose names={["after 1 day 2", "after 3 days 4", "they die back"]} at={BEGIN.findIndex((b) => b.join() === `${x},${y}`)} on={(i) => set(BEGIN[i])} label="A measurement" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="The area of the lilies over the days">
          <path className="rl-thin" d={Array.from({ length: 8 }, (_, i) => `M${X(-1.1)} ${Y(i + 1)}H${X(4.45)}`).join("") + [1, 2, 3, 4].map((i) => `M${X(i)} ${Y(0)}V${Y(8.4)}`).join("")} opacity={0.5} />
          <path className="axis" d={`M${X(-1.1)} ${Y(0)}H${X(4.45)}M${X(0)} ${Y(-0.2)}V${Y(8.5)}`} />
          <svg x="0" y={Y(8.6)} width={W} height={Y(0) - Y(8.6)} viewBox={`0 ${Y(8.6)} ${W} ${Y(0) - Y(8.6)}`}>
            <path className="rl-a" d={graph((u) => a ** u, X, Y, -1.1, 4.45, 160)} />
          </svg>
          {spot.map((u) => (
            <g key={u}>
              <path className="rl-dash" d={`M${round(X(u))} ${Y(0)}V${round(Y(a ** u))}H${X(0)}`} />
              <circle className="rl-dot" cx={round(X(u))} cy={round(Y(a ** u))} r={5.5} />
            </g>
          ))}
          <circle className="rl-dot--ink" cx={X(0)} cy={Y(1)} r={5} />
          {[0, 1, 2, 3, 4].map((i) => (
            <text key={i} x={X(i)} y={Y(0) + 26}>
              {i}
            </text>
          ))}
          {[1, 2, 4, 6, 8].map((i) => (
            <text key={i} className="rl-right" x={X(0) - 10} y={Y(i) - 6}>
              {i}
            </text>
          ))}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={y} min={0.25} max={8} says={`${short(y)} square metres after ${short(x)} days`} kind="b" label="The measurement" move={(u, v) => put((u - X0) / SX, (Y0 - v) / SY)} nudge={(d, up) => (up ? put(x, y + d / 4) : put(x + d / 4, y))} />
        </svg>
        <Said tall="14em">
          <p className="big">
            After {short(x)} {x === 1 ? "day" : "days"} {short(y)} m².
          </p>
          <p>
            After half this time the area is √{short(y)}, {exact(Math.sqrt(y)) ? "that is" : "nearly"} {short(Math.sqrt(y))}. After twice this time it is {short(y)}², {exact(y * y) ? "that is" : "nearly"} {short(y * y)}.
          </p>
          <p>
            One day brings {exact(a) ? "" : "nearly "}the factor {short(a)}.{" "}
            {T === null ? "With the factor 1 nothing ever changes." : a > 1 ? `The area doubles in ${span(T)}, wherever one begins.` : `Half of the area is gone after ${span(T)}, wherever one begins. It never reaches 0.`}
          </p>
        </Said>
      </div>
    </>
  );
}
