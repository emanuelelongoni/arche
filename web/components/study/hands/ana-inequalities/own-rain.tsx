"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { averages, squares } from "./rain";
import "./inequalities.css";

const GIVEN = [
  { name: "one day", rain: [1, 0, 0, 0, 0, 0, 0, 0] },
  { name: "every day the same", rain: [0.6, 0.6, 0.6, 0.6, 0.6, 0.6, 0.6, 0.6] },
  { name: "late", rain: [0, 0, 0, 0, 0, 0, 0, 1] },
  { name: "less every day", rain: [1, 0.8, 0.7, 0.6, 0.5, 0.4, 0.2, 0.1] },
];
const EVENINGS = 14;
const [L, WIDE, FLOOR, HIGH] = [22, 30, 232, 190];
const X = (day: number) => L + (day - 0.5) * WIDE;
const Y = (v: number) => FLOOR - v * HIGH;
const BAR = 420 / 4;

/** Rain on eight days, the averages of the evenings, and how the sums of the squares compare. */
export default function OwnRain() {
  const [rain, setRain] = useState(GIVEN[0].rain);
  const svg = useRef<SVGSVGElement>(null);
  const means = averages(rain, EVENINGS);
  const s = squares(rain);
  const none = s.rain === 0;
  const times = none ? 0 : s.averages / s.rain;
  const put = (i: number, v: number) => setRain(rain.map((w, k) => (k === i ? clamp(Math.round(v * 20) / 20, 0, 1) : w)));
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.rain.every((v, i) => v === rain[i]))} on={(i) => setRain(GIVEN[i].rain)} label="Rain to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 340" className="art art--square" role="group" aria-label={`The rain of eight days, ${rain.map((v) => dec(v)).join(", ")}, and the averages of the first ${EVENINGS} evenings`}>
          {rain.map((v, i) => (
            <rect key={i} x={X(i + 1) - WIDE / 2 + 2} y={Y(v).toFixed(1)} width={WIDE - 4} height={(v * HIGH).toFixed(1)} className="ai-wash" />
          ))}
          <path className="axis" d={`M${L} ${FLOOR}H${L + EVENINGS * WIDE}`} />
          {rain.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i + 1)} y={Number(Y(v).toFixed(1))} now={v} min={0} max={1} says={dec(v)} kind="a" label={`The rain of day ${i + 1}`} move={(_, y) => put(i, (FLOOR - y) / HIGH)} nudge={(d) => put(i, v + d * 0.05)} />
          ))}
          <path className="ai-other" d={`M${means.map((v, i) => `${X(i + 1)} ${Y(v).toFixed(1)}`).join("L")}`} pointerEvents="none" />
          {means.map((v, i) => (
            <circle key={i} cx={X(i + 1)} cy={Y(v).toFixed(1)} r={4} className="ai-full--b" pointerEvents="none" />
          ))}
          {[1, 8, EVENINGS].map((d) => (
            <text key={d} x={X(d)} y={FLOOR + 24}>
              {d}
            </text>
          ))}
          <rect x={L} y={286} width={(times * BAR).toFixed(1)} height={14} className="ai-full--b" />
          <path className="guide" d={[1, 2, 3, 4].map((k) => `M${L + k * BAR} 280V306`).join("")} />
          {[1, 2, 3, 4].map((k) => (
            <text key={k} x={L + k * BAR} y={328}>
              {k}
            </text>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {none ? (
            <p className="big">No rain, and all averages are 0.</p>
          ) : (
            <>
              <p>
                The squares of the rain add up to {dec(s.rain, 4).replace(/\.?0+$/, "")}, and the squares of all averages to about {dec(s.averages)}.
              </p>
              <p className="big">That is about {dec(times)} times as much.</p>
              <p>The brown points are the averages. They go on after the last evening that is drawn, and all of them are counted.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
