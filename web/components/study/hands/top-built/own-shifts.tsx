"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { apart, orbit, UNIT } from "./shifts";
import "./built.css";

const [W, S] = [640, 270];
const X = (v: number) => W / 2 + (v / UNIT) * S;
const [LO, HI] = [(-UNIT * W) / 2 / S, (UNIT * W) / 2 / S];

/** Two numbers of the reader's, their orbits under the shifts by multiples of 1/n, and the largest open sets of the kind "all points nearer than r" that keep them apart. */
export default function OwnShifts() {
  const svg = useRef<SVGSVGElement>(null);
  const [n, go] = useState(1);
  const [[x, y], put] = useState([UNIT / 10, Math.round(UNIT * 0.44)]);
  const gap = apart(x, y, n);
  const pull = (which: 0 | 1, v: number) => {
    const at = clamp(Math.round((v / UNIT) * 100), -110, 110) * (UNIT / 100);
    const p = Math.round(at);
    put(which ? [x, p] : [p, y]);
  };
  const near = (gap / 2 / UNIT) * S;
  const row = (c: number, name: "a" | "b", h: number) =>
    orbit(c, n, LO - UNIT, HI + UNIT).filter((p) => X(p) > -near && X(p) < W + near).map((p) => (
      <g key={p}>
        {gap > 0 && <path className={`orbit__${name}`} d={`M${clamp(X(p) - near, 0, W)} ${h}H${clamp(X(p) + near, 0, W)}`} />}
        {X(p) > 0 && X(p) < W && <circle className={`orbit__of-${name}`} cx={X(p)} cy={h} r={3.5} />}
      </g>
    ));
  return (
    <>
      <p>
        Two numbers are glued if they differ by a multiple of <Scrub value={n} min={1} max={12} px={18} label="The denominator n" show={(v) => (v === 1 ? "1" : `1/${v}`)} on={go} />. Pull x and y. Around their orbits stand the largest open sets that keep them apart, with the same room for both.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 150`} className="art" role="group" aria-label="Two orbits on the line">
        <path className="axis" d={`M0 70H${W}`} />
        {row(x, "a", 70)}
        {row(y, "b", 70)}
        {[-1, 0, 1].map((k) => (
          <text key={k} x={X(k * UNIT)} y={140}>
            {k < 0 ? "−1" : k}
          </text>
        ))}
        <path className="axis" d={`M${X(x)} 34V62M${X(y)} 34V62`} />
        <Grip svg={svg} x={X(x)} y={26} now={x / UNIT} min={-1.1} max={1.1} says={dec(x / UNIT)} kind="a" label="The number x" move={(p) => pull(0, ((p - W / 2) / S) * UNIT)} nudge={(d) => pull(0, x + (d * UNIT) / 100)} />
        <Grip svg={svg} x={X(y)} y={26} now={y / UNIT} min={-1.1} max={1.1} says={dec(y / UNIT)} kind="b" label="The number y" move={(p) => pull(1, ((p - W / 2) / S) * UNIT)} nudge={(d) => pull(1, y + (d * UNIT) / 100)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{gap < 1e-6 ? "One orbit. The two numbers are glued." : `Two orbits. The room for each is ${dec(gap / 2 / UNIT, 3)}.`}</p>
        <p>
          {gap < 1e-6 ? "So there is nothing to keep apart." : "No orbit meets both open sets. So these two points of the space of orbits can be kept apart."} The room for two orbits is never more than {n === 1 ? "1/4" : `1/${4 * n}`}, wherever they are.
        </p>
        <p>
          {n < 12
            ? "For each single n any two orbits have some room, and the space is a circle, of the length 1/n."
            : "Each single n gives a circle. But if all fractions may shift, then all these conditions hold at once, and no room is left."}
        </p>
      </div>
    </>
  );
}
