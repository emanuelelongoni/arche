"use client";

import { useRef } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { mean, told } from "./means";
import { LEAST, MOST, own } from "./prices";
import "./inequalities.css";

const GIVEN = [
  { name: "ups and downs", p: [10, 20, 12, 8, 18] },
  { name: "a calm year", p: [14, 15, 16, 15, 14] },
  { name: "one dear month", p: [8, 8, 8, 8, 30] },
  { name: "always the same", p: [12, 12, 12, 12, 12] },
];
const [L, R, FLOOR, TOP] = [30, 446, 300, 24];
const X = (p: number) => L + ((p - 3) / 29) * (R - L);
const Y = (v: number) => FLOOR - (v / 0.21) * (FLOOR - TOP);

/** Five months, five beads on the curve 1/p, and their centre of mass. */
export default function OwnPrices() {
  const { p } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [anna, ben] = [mean(p, 1), mean(p, -1)];
  const same = p.every((v) => v === p[0]);
  const put = (i: number, v: number) => own.set({ p: p.map((w, k) => (k === i ? clamp(Math.round(v), LEAST, MOST) : w)) });
  const curve = Array.from({ length: 109 }, (_, i) => 4.9 + i * 0.25).map((v) => `${X(v).toFixed(1)} ${Y(1 / v).toFixed(1)}`);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.every((v, i) => v === p[i]))} on={(i) => own.set({ p: GIVEN[i].p })} label="Prices to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 340" className="art art--square" role="group" aria-label={`The curve of one over the price, with a bead for each of the prices ${p.join(", ")}, and their centre of mass above ${told(anna)}`}>
          <path className="axis" d={`M${L} ${FLOOR}H${R}`} />
          <path className="ai-line" d={`M${curve.join("L")}`} />
          <path className="guide" d={`M${X(anna).toFixed(1)} ${FLOOR}V${Y(1 / ben).toFixed(1)}`} />
          {[10, 20, 30].map((v) => (
            <text key={v} x={X(v)} y={FLOOR + 28}>
              {v}
            </text>
          ))}
          {p.map((v, i) => (
            <Grip key={i} svg={svg} x={X(v)} y={Y(1 / v)} now={v} min={LEAST} max={MOST} kind="a" label={`The price in month ${i + 1}`} move={(x) => put(i, 3 + ((x - L) / (R - L)) * 29)} nudge={(d) => put(i, v + d)} />
          ))}
          <circle cx={X(anna).toFixed(1)} cy={Y(1 / anna).toFixed(1)} r={5} className="ai-open" pointerEvents="none" />
          <circle cx={X(anna).toFixed(1)} cy={Y(1 / ben).toFixed(1)} r={8} className="ai-full--b" pointerEvents="none" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>The prices are {p.slice(0, 4).join(", ")} and {p[4]}.</p>
          <p className="big">{same ? `Both pay ${told(anna)} for a kilogram.` : `Anna pays ${told(anna)} for a kilogram, and Ben ${told(ben)}.`}</p>
          <p>
            {same
              ? "All the beads are at one place, and so is their centre of mass. This is the only way in which Ben can lose his advantage."
              : `The brown point is the centre of mass of the beads. The hollow point on the curve below it is what a unit of money would buy at the steady price ${told(anna)}.`}
          </p>
        </div>
      </div>
    </>
  );
}
