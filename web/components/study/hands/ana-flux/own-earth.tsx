"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import { BORDERS, KM, density, inside, mean, pull } from "./shells";

const GIVEN = [
  { name: "nearly the Earth", rho: [12.4, 10.8, 4.8, 3.6] },
  { name: "even", rho: [5.6, 5.6, 5.6, 5.6] },
  { name: "hollow", rho: [0, 0, 8, 8] },
  { name: "heavy outside", rho: [2, 2, 4, 14] },
];
const [L, W] = [30, 260];
const X = (r: number) => L + r * W;
/** Above, the pull. Below, the densities. */
const [GROUND, G1] = [190, 9.5];
const Y = (g: number) => GROUND - g * G1;
const [FLOOR, D] = [352, 8];
const TOP = 16;
const FAR = 1.55;

/** A ball of four even shells with densities of the reader's choice, and the pull at every distance from the centre. */
export default function OwnEarth() {
  const [{ rho, r }, put] = useState({ rho: GIVEN[0].rho, r: 0.9 });
  const svg = useRef<SVGSVGElement>(null);
  const setR = (v: number) => put((o) => ({ ...o, r: clamp(Math.round(v * 100) / 100, 0, 1.5) }));
  const lift = (i: number, v: number) => put((o) => ({ ...o, rho: o.rho.map((d, k) => (k === i ? clamp(Math.round(v * 5) / 5, 0, TOP) : d)) }));
  const g = pull(rho, r);
  const all = inside(rho, 1);
  const here = density(rho, r);
  const deep = r > 0 ? mean(rho, r) : 0;
  const depth = Math.round((1 - r) * KM);
  const curve = Array.from({ length: 311 }, (_, i) => (i * FAR) / 310);
  const highest = Math.max(...curve.map((s) => pull(rho, s)));
  /** The scale follows, if the ball becomes much heavier than the Earth. */
  const k = Math.min(1, 17.5 / Math.max(highest, 1));
  const two = (2 / 3) * deep;
  const part = all > 0 ? (inside(rho, Math.min(r, 1)) / all) * 100 : 0;
  const where = r === 0 ? "At the centre" : depth > 0 ? `${depth.toLocaleString("en-GB")} kilometres down` : depth === 0 ? "On the surface" : `${(-depth).toLocaleString("en-GB")} kilometres above the ground`;
  let more: string;
  if (all === 0) more = "There is no mass at all.";
  else if (r === 0) more = "All directions are alike here, so the pull can have none.";
  else if (r > 1) more = "Out here only the whole mass counts, as if it sat at the centre.";
  else if (inside(rho, r) === 0) more = "Nothing lies deeper than you. You are in the hollow, and there is no pull anywhere in it.";
  else if (Math.abs(here - two) < 0.005) more = "Just below you the rock has nearly two thirds of the mean density of what lies deeper. At first the pull hardly changes on the way down.";
  else more = `Just below you the density is ${dec(here, 1)}, and two thirds of the mean density of all that lies deeper are ${dec(two)}. So the pull ${here < two ? "grows" : "gets weaker"} at first on the way down.`;
  return (
    <>
      <p>Pull the green points to give each of the four shells its density. Then pull the other point to where you are, down a shaft or up into the sky.</p>
      <Choose names={GIVEN.map((q) => q.name)} at={GIVEN.findIndex((q) => q.rho.every((d, i) => d === rho[i]))} on={(i) => put({ rho: GIVEN[i].rho, r })} label="A ball to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 390" className="art art--square" role="group" aria-label={`The pull at each distance from the centre of a ball with the densities ${rho.join(", ")}`}>
          <path className="axis" d={`M${L} ${GROUND}H${X(FAR)}`} />
          <path className="guide" d={`M${X(1)} 14V${FLOOR}`} />
          <path className="law" d={`M${curve.map((s) => `${X(s).toFixed(1)} ${Y(pull(rho, s) * k).toFixed(1)}`).join("L")}`} />
          <text x={X(FAR)} y={26} style={{ textAnchor: "end" }}>
            the pull
          </text>
          <path className="hop hop-b" d={`M${X(r).toFixed(1)} ${Y(g * k).toFixed(1)}V${GROUND}`} />
          <circle cx={X(r).toFixed(1)} cy={Y(g * k).toFixed(1)} r={6} className="weight" />
          {rho.map((d, i) => (
            <rect key={i} className="under" x={X(BORDERS[i]).toFixed(1)} y={FLOOR - d * D} width={((BORDERS[i + 1] - BORDERS[i]) * W - 2).toFixed(1)} height={d * D} />
          ))}
          <path className="axis" d={`M${L} ${FLOOR}H${X(1)}`} />
          <text x={X(1) + 10} y={FLOOR - 6} style={{ textAnchor: "start" }}>
            the density
          </text>
          <text x={L} y={380}>
            centre
          </text>
          <text x={X(1)} y={380}>
            surface
          </text>
          {rho.map((d, i) => (
            <Grip key={i} svg={svg} x={Number(X((BORDERS[i] + BORDERS[i + 1]) / 2).toFixed(1))} y={FLOOR - d * D} now={d} min={0} max={TOP} says={`${dec(d, 1)} grams in a cubic centimetre`} kind="a" label={`The density of shell ${i + 1}, counted from the centre`} move={(_, y) => lift(i, (FLOOR - y) / D)} nudge={(e) => lift(i, d + e / 5)} />
          ))}
          <Grip svg={svg} x={Number(X(r).toFixed(1))} y={GROUND} now={r} min={0} max={1.5} says={where} kind="b" label="Where you are" move={(x) => setR((x - L) / W)} nudge={(d) => setR(r + d / 100)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            {where} the pull is {dec(g)} metres per second in each second.
          </p>
          <p>{all === 0 || part === 0 ? "" : r > 0 && r < 1 ? `${part < 0.05 ? "Hardly any" : `${part < 10 ? dec(part, 1) : Math.round(part)} percent`} of the mass lies deeper than you. The rest does nothing.` : r >= 1 ? "The whole ball pulls." : ""}</p>
          <p>{more}</p>
        </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>
        Calculated for a ball as large as the Earth. The four densities of the first ball are means over a measured profile, rounded.{k < 1 ? " The curve is drawn smaller, so that it fits." : ""}
      </p>
    </>
  );
}
