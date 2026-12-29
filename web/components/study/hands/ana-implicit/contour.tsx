"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { LANDS, tangent, type Land } from "./lands";

const [CX, CY, ONE] = [235, 235, 118];
const X = (x: number) => CX + ONE * x;
const Y = (y: number) => CY - ONE * y;
const show = (v: number) => (Math.abs(v) < 0.005 ? "0" : v.toFixed(2).replace("-", "−"));

const nearest = (land: Land, x: number, y: number) => {
  let best = land.from;
  let far = Infinity;
  for (let i = 0; i <= 600; i++) {
    const s = land.from + ((land.to - land.from) * i) / 600;
    const [u, v] = land.way(s);
    const d = Math.hypot(u - x, v - y);
    if (d < far) [best, far] = [s, d];
  }
  return best;
};

/** A point on a curve given by an equation, the two slopes there, and what can be solved for. */
export default function Contour() {
  const [k, setK] = useState(0);
  const [s, setS] = useState(LANDS[0].begin);
  const svg = useRef<SVGSVGElement>(null);
  const land = LANDS[k];
  const [x, y] = land.way(s);
  const g = land.slope(x, y);
  const [zx, zy] = g.map((v) => Math.abs(v) < 0.02);
  const t = tangent(g);
  const put = (v: number) => setS(clamp(v, land.from, land.to));
  const steps = Array.from({ length: 301 }, (_, i) => land.way(land.from + ((land.to - land.from) * i) / 300));
  return (
    <>
      <Choose
        names={LANDS.map((l) => l.name)}
        at={k}
        on={(i) => {
          setK(i);
          setS(LANDS[i].begin);
        }}
        label="The equation"
      />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label={`The curve ${land.name} and a point on it`}>
          <path className="axis" d={`M10 ${CY}H460M${CX} 10V460`} />
          <path className="rl-a" d={"M" + steps.map((p) => `${round(X(p[0]))} ${round(Y(p[1]))}`).join("L")} />
          {!(zx && zy) && <path className="rl-b" d={`M${round(X(x - 0.6 * t[0]))} ${round(Y(y - 0.6 * t[1]))}L${round(X(x + 0.6 * t[0]))} ${round(Y(y + 0.6 * t[1]))}`} />}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={Number(s.toFixed(2))} min={Number(land.from.toFixed(2))} max={Number(land.to.toFixed(2))} says={`${show(x)} to the right and ${show(y)} up`} kind="b" label="The point on the curve" move={(px, py) => put(nearest(land, (px - CX) / ONE, (CY - py) / ONE))} nudge={(d) => put(Math.abs(s + d * 0.05) < 0.02 ? 0 : s + d * 0.05)} />
        </svg>
        <Said tall="15em">
          <p className="big">{zx && zy ? "The ground is level here." : zy ? "Solve for x here, not for y." : zx ? "Solve for y here, not for x." : "Here one can solve for y, and also for x."}</p>
          <p>
            At ({show(x)}, {show(y)}) the slope in the direction of x is {show(g[0])}, in the direction of y it is {show(g[1])}.
          </p>
          <p>
            {zx && zy
              ? "Both slopes are 0, and the theorem says nothing. Here the curve crosses itself."
              : zy
                ? k === 2
                  ? "The theorem gives x as a function of y. It says nothing about y. In fact y is a function of x here too, but one that stands upright."
                  : "The curve stands upright. Near the point a vertical line on one side meets it twice, and on the other side not at all."
                : `As a function of x the solution has the slope ${show(-g[0] / g[1])}.`}
          </p>
        </Said>
      </div>
      <p className="lab">Pull the point along the curve.</p>
    </>
  );
}
