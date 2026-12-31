"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Pieces, Say } from "../prob-shared/parts";
import { cheapest, energy } from "./hills";
import "./flat-hills.css";

const K = 6;
const NAMES = ["line", "plane", "space"];
const D = [1, 2, 3] as const;
const [LEFT, STEP, FOOT, TOP] = [62, 56, 262, 24];
const X = (j: number) => LEFT + j * STEP;
const Y = (h: number) => FOOT - h * (FOOT - TOP);
const WAYS = [
  { name: "even slope", h: cheapest(1, K) },
  { name: "equal steps", h: cheapest(2, K) },
  { name: "mostly near", h: cheapest(3, K) },
  { name: "a cliff", h: [1, 0, 0, 0, 0, 0, 0] },
];
const LEAST = D.map((d) => energy(d, cheapest(d, K)));
const same = (a: number[], b: number[]) => a.every((v, i) => Math.abs(v - b[i]) < 1e-9);
/** Two decimals, or more where the number is small. */
const price = (v: number) => dec(v, v < 0.1 ? 3 : 2);

/** A hill over the unit ball whose heights at the distances 2, 4, …, 32 the reader sets, and its price on the line, in the plane and in space. */
export default function OwnHill() {
  const svg = useRef<SVGSVGElement>(null);
  const [h, put] = useState([1, 0.9, 0.8, 0.6, 0.3, 0.1, 0]);
  /** The hill never rises on its way out: each height stays between its neighbours. */
  const lift = (j: number, v: number) => put(h.map((old, i) => (i === j ? clamp(Math.round(v * 100) / 100, h[j + 1], h[j - 1]) : old)));
  const cost = D.map((d) => energy(d, h));
  const near = D.filter((d) => cost[d - 1] < 1.05 * LEAST[d - 1]);
  return (
    <>
      <p>The hill has the height 1 up to the distance 1, and the height 0 from the distance 64 on. Pull at the five points between.</p>
      <Choose names={WAYS.map((w) => w.name)} at={WAYS.findIndex((w) => same(w.h, h))} on={(i) => put(WAYS[i].h)} label="Hills to begin with" />
      <div className="duo hill-tool">
        <svg ref={svg} viewBox="0 0 420 300" className="art" role="group" aria-label="The height of the hill at each distance">
          <path className="hill-gain" d={`M10 ${FOOT}V${TOP}${h.map((v, j) => `L${X(j)} ${Y(v).toFixed(1)}`).join("")}Z`} />
          <path className="axis" d={`M10 ${FOOT}H${X(K)}`} />
          <path className="hill-line" d={`M10 ${TOP}${h.map((v, j) => `L${X(j)} ${Y(v).toFixed(1)}`).join("")}`} />
          {h.map((_, j) => (
            <text key={j} x={X(j)} y={FOOT + 34} textAnchor="middle">
              {2 ** j}
            </text>
          ))}
          {h.slice(1, K).map((v, i) => (
            <Grip key={i} svg={svg} x={X(i + 1)} y={+Y(v).toFixed(1)} now={Math.round(100 * v)} min={0} max={100} says={`${dec(v)} high`} kind="a" label={`Height at the distance ${2 ** (i + 1)}`} move={(_, y) => lift(i + 1, (FOOT - y) / (FOOT - TOP))} nudge={(s) => lift(i + 1, v + 0.02 * s)} />
          ))}
        </svg>
        <Say tall={15} narrow={17}>
          <p className="big">{near.length === 0 ? "There are cheaper hills in all three." : `Hardly any is cheaper ${near.map((d) => (d === 1 ? "on the line" : d === 2 ? "in the plane" : "in space")).join(" and ")}.`}</p>
          <p>It costs about</p>
          <Pieces full={1} rows={D.map((d) => ({ name: NAMES[d - 1], parts: [Math.min(1, LEAST[d - 1] / cost[d - 1])], says: price(cost[d - 1]) }))} />
          <p>
            The least prices of hills of this kind are about {price(LEAST[0])}, {price(LEAST[1])} and {price(LEAST[2])}.
          </p>
        </Say>
      </div>
      <p className="lab">To the right each step doubles the distance. So a cone looks bent here. A full bar means that the hill is the cheapest one. With more and more rings the least price tends to 0 on the line and in the plane. In space it stays above 4π, about 12.57.</p>
    </>
  );
}
