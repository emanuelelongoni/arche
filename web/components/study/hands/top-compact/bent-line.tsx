"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { bent, roots } from "./bent";
import "./bent-line.css";

// The circle of diameter D touches the line at 0. One unit of the line is U long.
const [CX, FLOOR, D, U] = [320, 244, 212, 44];
const TOP = FLOOR - D;
const [EY, EU] = [306, 1000];
const place = (x: number): [number, number] => {
  const [a, h] = bent(x, U / D);
  return [CX + D * a, FLOOR - D * h];
};
const show = (x: number) => dec(x, 2);

/** The solutions of e x² − x + 1 = 0 on the line, and on the circle that arises from the line and one new point. */
export default function BentLine() {
  const [e, setE] = useState(0.12);
  const svg = useRef<SVGSVGElement>(null);
  const xs = roots(e);
  const move = (v: number) => setE(clamp(Math.round(v * 100) / 100, -0.25, 0.25));
  return (
    <>
      <p>Pull ε slowly through 0, and watch the second solution on the line and on the circle.</p>
      <svg ref={svg} viewBox="0 0 640 336" className="art bent" role="group" aria-label="The two solutions of ε x² − x + 1 = 0, on a line and on a circle">
        <path className="line" d={`M12 ${FLOOR}H628`} />
        {[-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6].map((n) => (
          <path key={n} className="guide" d={`M${CX + U * n} ${FLOOR - 4}v8`} />
        ))}
        <circle className="round" cx={CX} cy={TOP + D / 2} r={D / 2} />
        {xs.map((x, i) => {
          const [px, py] = place(x);
          const on = Math.abs(x) <= 6.9;
          // Rays that leave the picture end at its edge.
          const t = on ? 1 : 308 / Math.abs(U * x);
          const end = on ? [CX + U * x, FLOOR] : [CX + Math.sign(x) * 308, TOP + D * t];
          return (
            <g key={i} className={i ? "root root--far" : "root"}>
              <path className="ray" d={Number.isFinite(x) ? `M${CX} ${TOP}L${end[0].toFixed(1)} ${end[1].toFixed(1)}` : `M12 ${TOP}H628`} />
              {on && <circle cx={CX + U * x} cy={FLOOR} r={5} />}
              <circle cx={px} cy={py} r={7} />
            </g>
          );
        })}
        <circle className="new" cx={CX} cy={TOP} r={4.5} />
        <text x={CX} y={TOP - 14} textAnchor="middle">
          ∞
        </text>
        <text x={CX} y={FLOOR + 22} textAnchor="middle">
          0
        </text>
        <text x={CX + U} y={FLOOR + 22} textAnchor="middle">
          1
        </text>
        <path className="guide" d={`M${CX - 250} ${EY}H${CX + 250}M${CX} ${EY - 6}v12`} />
        <text x={CX + 272} y={EY + 5}>
          ε
        </text>
        <Grip svg={svg} x={CX + EU * e} y={EY} now={Math.round(e * 100)} min={-25} max={25} says={dec(e)} kind="b" label="The number ε" move={(x) => move((x - CX) / EU)} nudge={(d) => move(e + d * 0.01)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">{e === 0 ? "ε = 0: x = 1, and the second solution is the new point." : e === 0.25 ? "ε = 0.25: both solutions are x = 2." : `ε = ${dec(e)}: x ≈ ${show(xs[0])} and x ≈ ${show(xs[1])}.`}</p>
        <p>{e === 0 ? "On the line there is only one solution. On the circle the equation for 1/x has a second one, 1/x = 0, and it belongs to ∞." : e > 0 ? "The second solution is on the right. The smaller ε is, the farther away it is." : "The second solution is on the left. The nearer ε is to 0, the farther away it is."}</p>
      </div>
    </>
  );
}
