"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { once, rotate, twice, type V } from "./rotations.ts";
import "./coverings.css";

const [L, W, Y] = [80, 480, 300];
const PLATES = 33;
const [X0, X1] = [50, 590];

/** A belt with one or two full turns, as a path of rotations. */
export default function Belt() {
  const [two, setTwo] = useState(0);
  const [at, setAt] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setAt(clamp(Math.round(v), 0, 30));
  const q = (s: number) => (two ? twice((at * Math.PI) / 60, s) : once(s));
  const plates = Array.from({ length: PLATES }, (_, k) => {
    const s = k / (PLATES - 1);
    const x = X0 + (X1 - X0) * s;
    const see = (v: V) => {
      const [a, b, c] = rotate(q(s), v);
      return [(x + a + 0.35 * b).toFixed(1), (125 - c - 0.3 * b).toFixed(1)].join(" ");
    };
    return { d: `M${([[-7, -44, 0], [7, -44, 0], [7, 44, 0], [-7, 44, 0]] as V[]).map(see).join("L")}Z`, edge: `M${see([-7, 44, 0])}L${see([7, 44, 0])}` };
  });
  const lift = (s: number) => q(s)[0];
  return (
    <>
      <p>Each plate shows the directions at one place along the belt, and those at the two ends are held. How a real belt moves through space is not shown. The curve below shows the first coordinate of the quaternion that is carried along.</p>
      <Choose names={["one full turn", "two full turns"]} at={two} on={(i) => (setTwo(i), setAt(0))} label="How many turns" />
      <svg ref={svg} viewBox="0 0 640 330" className="art cov" role="group" aria-label="A belt between two held ends">
        {plates.map((p, k) => (
          <g key={k}>
            <path className="plate-of-belt" d={p.d} />
            <path className="edge" d={p.edge} />
          </g>
        ))}
        <path className="thin" d={`M${X0} 225H${X1}`} />
        <path className="way" d={`M${Array.from({ length: 97 }, (_, k) => `${(X0 + ((X1 - X0) * k) / 96).toFixed(1)} ${(225 - 24 * lift(k / 96)).toFixed(1)}`).join("L")}`} />
        <text x={X0 - 10} y={206} textAnchor="end">
          1
        </text>
        <text x={X1 + 8} style={{ textAnchor: "start" }} y={(225 - 24 * lift(1) + 5).toFixed(1)}>
          {two ? "1" : "−1"}
        </text>
        {two === 1 && <path className="guide" d={`M${L} ${Y}H${L + W}`} />}
        {two === 1 && <Grip svg={svg} x={L + (W * at) / 30} y={Y} now={at} min={0} max={30} says={at === 30 ? "pulled together" : `step ${at} of 30`} kind="b" label="Pull the way of the directions together" move={(x) => move(((x - L) * 30) / W)} nudge={(d) => move(at + d)} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">{two ? (at === 30 ? "All plates have the same directions, and those at the ends were never turned." : "The quaternion comes back to 1.") : "The quaternion ends at −1."}</p>
        <p>{two ? "So the way in the group of rotations can be pulled together. Pull at the point." : "While the ends are held, it cannot change to 1. So one full turn stays in the belt."}</p>
      </div>
    </>
  );
}
