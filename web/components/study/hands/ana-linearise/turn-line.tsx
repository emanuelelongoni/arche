"use client";

import { useRef } from "react";
import { frame, type Box, type Vec } from "../contours";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { parabolas, stretch } from "./forms";
import "../ana-contract/maps.css";

const GIVEN = [
  { name: "steep", deg: 60 },
  { name: "half as high", deg: 26.6 },
  { name: "nearly level", deg: 4 },
  { name: "exactly level", deg: 0 },
];
/** The line that the reader turns, and the shortest stretch met so far. */
const own = kept({ deg: 60, least: stretch(60) });
const BOX: Box = { x: [-1.25, 1.25], y: [-0.9, 1.6] };
const { X, Y, P } = frame(BOX, 450, 450, 5, 5);
const W = 440;
const between = (k: number) => Array.from({ length: 81 }, (_, i): Vec => [-1.35 + (i * 2.7) / 80, k * (-1.35 + (i * 2.7) / 80) ** 2]);

/** A straight line through (0, 0) that the reader turns, and the ground along it. */
export default function TurnLine() {
  const { deg, least } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const turn = (to: number) => {
    const d = clamp(Math.abs(to) < 5 ? Math.round(to * 10) / 10 : Math.round(to), 0, 90);
    own.set({ deg: d, least: Math.min(own.now().least, stretch(d)) });
  };
  const u: Vec = [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
  const s = stretch(deg);
  const T = Math.min(2.6 * s, 1.3);
  const ground = Array.from({ length: 121 }, (_, i): Vec => [-T + (i * T) / 60, 0]).map(([t]): Vec => [t, parabolas(t * u[0], t * u[1])]);
  // The dip between the parabolas sets the measure, so that it can be seen for every line.
  const dip = s === Infinity || T <= s ? 0 : -Math.min(...ground.map((g) => g[1]));
  const tall = Math.max(6 * dip, dip ? 0 : ground[120][1]) || 1;
  const Q = frame({ x: [-T, T], y: [-tall / 4, tall] }, W, 330, 10, 5);
  const r = 1.12;
  const d = `M${ground.map(([t, h]) => Q.P([t, h])).join("L")}`;
  return (
    <>
      <p>Turn the line. In the coloured strip the ground is lower than at the start, and the second picture shows the ground along your line. Find a line whose stretch is as short as possible. Begin with one that is</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.deg === deg)} on={(i) => (i === 1 ? own.set({ deg: 26.6, least: Math.min(least, stretch(26.6)) }) : turn(GIVEN[i].deg))} label="A line to begin with" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square art--cut" role="group" aria-label={`Two parabolas, and a line that rises at ${dec(deg, 1)} degrees`}>
          <path className="below" d={`M${[...between(1), ...between(2).reverse()].map(P).join("L")}Z`} />
          <path className="axis" d={`M${P([-1.3, 0])}L${P([1.3, 0])}`} />
          <path className="drawn" d={`M${P([-1.7 * u[0], -1.7 * u[1]])}L${P([1.7 * u[0], 1.7 * u[1]])}`} />
          <circle className="spot" cx={X(0)} cy={Y(0)} r={6} />
          <text x={X(0.6)} y={Y(0) + 60}>
            higher
          </text>
          <text x={X(-0.6)} y={Y(1.35)}>
            higher
          </text>
          <Grip svg={svg} x={X(r * u[0])} y={Y(r * u[1])} now={deg} says={`${dec(deg, 1)} degrees`} kind="a" label="Turn the line" move={(px, py) => turn((Math.atan2(Y(0) - py, px - X(0)) * 180) / Math.PI)} nudge={(k) => turn(deg + (deg + k < 5 ? k / 5 : k))} />
        </svg>
        <svg viewBox="0 0 460 390" className="art art--square art--cut" role="img" aria-label="The height of the ground along the line">
          <path className="ground" d={`${d}V500H10Z`} />
          <path className="guide" d={`M10 ${Q.Y(0)}H450`} />
          <circle className="spot" cx={Q.X(0)} cy={Q.Y(0)} r={6} />
          {T > s && <path className="touch" d={`M${Q.X(s)} ${Q.Y(0) + 34}V${Q.Y(0) - 60}`} />}
          <text x={Q.X(0)} y={382}>
            from −{dec(T, T < 0.1 ? 3 : 2)} to {dec(T, T < 0.1 ? 3 : 2)}
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{s === Infinity ? "Here the ground goes up all the way." : `On this line all is well for a distance of ${dec(s, s < 0.1 ? 4 : 2)}.`}</p>
        <p>
          {s === Infinity ? (deg === 0 ? "The line touches both parabolas and never comes between them. But turn it by a tenth of a degree." : "Straight up, the line meets the parabolas only at the starting point.") : "After that the line is between the parabolas, and you are lower than at the start."}{" "}
          {least < Infinity && `Your shortest stretch so far is ${dec(least, least < 0.1 ? 4 : 2)}. ${least < 0.0009 ? "A smaller turn makes it shorter still. There is no shortest one." : ""}`}
        </p>
      </div>
    </>
  );
}
