"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { lineErrors } from "./best";
import "./functions.css";

const [L, R, FLOOR, TOP] = [34, 436, 300, 60];
const HIGH = 1.25;
const X = (x: number) => L + x * (R - L);
const Y = (v: number) => FLOOR - (v / HIGH) * (FLOOR - TOP);
const ROOT = `M${Array.from({ length: 81 }, (_, i) => `${X((i / 80) ** 2).toFixed(1)} ${Y(i / 80).toFixed(1)}`).join("L")}`;
/** Three decimals at most, with "about" before it if it is rounded. */
const told = (v: number) => {
  const r = Math.round(v * 1000) / 1000;
  return `${Math.abs(r - v) < 1e-9 ? "" : "about "}${dec(r, 3).replace(/\.?0+$/, "")}`;
};

/** One line in place of the square root: the reader moves its two ends, in fortieths. */
export default function OwnLine() {
  const [[u, v], setEnds] = useState<[number, number]>([0, 40]);
  const svg = useRef<SVGSVGElement>(null);
  const { all, most, worst } = lineErrors(u / 40, v / 40);
  const put = (i: 0 | 1, w: number) => setEnds((e) => (i ? [e[0], clamp(Math.round(w), 0, 50)] : [clamp(Math.round(w), 0, 50), e[1]]));
  const best = u === 5 && v === 45;
  const line = (x: number) => u / 40 + ((v - u) / 40) * x;
  return (
    <div className="duo">
      <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The square root over the interval from 0 to 1, and a line with the height ${dec(u / 40, 3)} at 0 and ${dec(v / 40, 3)} at 1`}>
        <path className="axis" d={`M${L} ${FLOOR}H${R}`} />
        <path className="af-line" d={ROOT} />
        <path className="af-other" d={`M${X(0)} ${Y(u / 40).toFixed(1)}L${X(1)} ${Y(v / 40).toFixed(1)}`} />
        {all.map((p) => (
          <path key={p.x} className={worst.includes(p) ? "af-gap" : "af-gap af-gap--small"} d={`M${X(p.x).toFixed(1)} ${Y(Math.sqrt(p.x)).toFixed(1)}V${Y(line(p.x)).toFixed(1)}`} />
        ))}
        <text x={X(0)} y={FLOOR + 28}>
          0
        </text>
        <text x={X(1)} y={FLOOR + 28}>
          1
        </text>
        {([u, v] as const).map((w, i) => (
          <Grip key={i} svg={svg} x={X(i)} y={Y(w / 40)} now={w / 40} min={0} max={1.25} kind="b" label={`The height of the line at ${i}`} move={(_, y) => put(i as 0 | 1, ((FLOOR - y) / (FLOOR - TOP)) * HIGH * 40)} nudge={(d) => put(i as 0 | 1, w + d)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">The greatest error is {told(most)}.</p>
        <p>
          {worst.length === 3
            ? "It is reached at three places."
            : worst.length === 2
              ? `It is reached at two places, at x = ${told(worst[0].x)} and at x = ${told(worst[1].x)}.`
              : `It is reached at x = ${told(worst[0].x)}, where the line is too ${worst[0].e > 0 ? "low" : "high"}.`}
        </p>
        <p>{best ? "Whatever you move now, one of the three becomes larger." : "The upright strokes show where the error is largest above and below the line, and at the ends."}</p>
      </div>
    </div>
  );
}
