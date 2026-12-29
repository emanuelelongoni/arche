"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import "./lake.css";
import { area, inside, parts, reach, roll, shore } from "./planimeters";
import type { P } from "./loops";

/** One square of the paper is one unit. */
const U = 26;
const [A, B, C] = [7, 8, 4];
const MIDDLE: P = [11.5, 7];
const LAKES = [
  { name: "a round lake", far: [2.6, 2.6, 2.6, 2.6, 2.6, 2.6] },
  { name: "with a bay", far: [3.2, 2.8, 1.2, 3, 3.2, 2.6] },
  { name: "a long one", far: [4, 2, 2, 4, 2, 2] },
];
const X = (x: number) => 14 + x * U;
const Y = (y: number) => 334 - y * U;
const half = (v: number) => Math.round(v * 2) / 2;

/** The reader's lake and pole, and the pin that runs along the shore while the wheel rolls and slides. */
export default function OwnPlanimeter() {
  const [{ far, pole, at }, put] = useState<{ far: number[]; pole: P; at: number }>({ far: LAKES[1].far, pole: [4.5, 1.5], at: 20 });
  const set = (s: Partial<{ far: number[]; pole: P; at: number }>) => put((o) => ({ ...o, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const line = useMemo(() => shore(MIDDLE, far), [far]);
  const rolled = useMemo(() => roll(pole, line, A, B, C), [pole, line]);
  const size = area(line);
  const n = line.length;
  const way = useMemo(() => parts(line), [line]);
  // The corner that is nearest to this part of the length.
  const i = way.reduce((best, w, k) => (Math.abs(w - at / 100) < Math.abs(way[best] - at / 100) ? k : best), 0);
  const pin = line[i % n];
  const within = inside(pole, line);
  const stretch = (k: number, v: number) => set({ far: far.map((r, j) => (j === k ? clamp(half(v * 2) / 2, 0.75, 4) : r)) });
  const move = (x: number, y: number) => set({ pole: [clamp(half(x), 0, 17), clamp(half(y), 0, 12.5)] });
  const path = line.map(([x, y]) => `${X(x).toFixed(1)} ${Y(y).toFixed(1)}`).join("L");
  const joint = rolled?.joints[i];
  const now = rolled ? rolled.way[i] * B : 0;
  const all = rolled ? rolled.way[n] * B : 0;
  let wheel = null;
  if (joint) {
    const [ex, ey] = [(pin[0] - joint[0]) / B, (joint[1] - pin[1]) / B];
    const [wx, wy] = [X(joint[0]) + ex * C * U, Y(joint[1]) + ey * C * U];
    wheel = <path className="roller" d={`M${(wx - 11 * ey).toFixed(1)} ${(wy + 11 * ex).toFixed(1)}L${(wx + 11 * ey).toFixed(1)} ${(wy - 11 * ex).toFixed(1)}`} />;
  }
  return (
    <>
      <p>Shape the lake with the green points, put the pole where you like, and lead the pin once round the shore.</p>
      <Choose names={LAKES.map((l) => l.name)} at={LAKES.findIndex((l) => l.far.every((v, k) => v === far[k]))} on={(k) => set({ far: LAKES[k].far })} label="A lake to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`A planimeter at a lake of ${dec(size, 1)} squares`}>
          <path className="paper" d={`${Array.from({ length: 18 }, (_, k) => `M${X(k)} ${Y(0)}V${Y(12.5)}`).join("")}${Array.from({ length: 13 }, (_, k) => `M${X(0)} ${Y(k)}H${X(17)}`).join("")}`} />
          <path className="water" d={`M${path}Z`} />
          {joint && <path className="rod" d={`M${X(pole[0])} ${Y(pole[1])}L${X(joint[0]).toFixed(1)} ${Y(joint[1]).toFixed(1)}L${X(pin[0]).toFixed(1)} ${Y(pin[1]).toFixed(1)}`} />}
          {wheel}
          {joint && <circle cx={X(joint[0]).toFixed(1)} cy={Y(joint[1]).toFixed(1)} r={6} className="unknown" />}
          {far.map((r, k) => {
            const a = (Math.PI * k) / 3;
            const [c, s] = [Math.cos(a), Math.sin(a)];
            return <Grip key={k} svg={svg} x={Number(X(MIDDLE[0] + r * c).toFixed(1))} y={Number(Y(MIDDLE[1] + r * s).toFixed(1))} now={r} min={0.75} max={4} kind="a" label={`The shore in the direction ${60 * k} degrees`} move={(x, y) => stretch(k, ((x - X(MIDDLE[0])) * c - (y - Y(MIDDLE[1])) * s) / U)} nudge={(d) => stretch(k, r + d / 4)} />;
          })}
          {joint && <circle cx={X(pin[0]).toFixed(1)} cy={Y(pin[1]).toFixed(1)} r={5} className="found" pointerEvents="none" />}
          <Grip svg={svg} x={X(pole[0])} y={Y(pole[1])} now={pole[0]} min={0} max={17} says={`${pole[0]} to the right, ${pole[1]} up`} kind="b" label="The pole" move={(x, y) => move((x - 14) / U, (334 - y) / U)} nudge={(d, up) => move(up ? pole[0] : pole[0] + d / 2, up ? pole[1] + d / 2 : pole[1])} />
        </svg>
        <div>
          <label className="zoom">
            Pin
            <input type="range" min={0} max={100} value={at} aria-valuetext={`about ${at} percent of the shore`} onChange={(e) => set({ at: Number(e.target.value) })} />
          </label>
          <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
            {!rolled ? (
              <>
                <p className="big">The pin does not get round.</p>
                <p>{reach(pole, line)[0] <= Math.abs(B - A) ? "Some of the shore is too near to the pole: arm and rod would be folded into one line." : "Some of the shore is too far from the pole for arm and rod."} Put the pole somewhere else.</p>
              </>
            ) : (
              <>
                <p className="big">
                  {i < n ? `So far the rod times the travel of the wheel is ${dec(now, 1)}.` : `Once round, the rod times the travel of the wheel is ${dec(all, 1)}.`}
                </p>
                <p>The lake has {dec(size, 1)} squares.</p>
                <p>
                  {within
                    ? rolled.round
                      ? `The pole lies in the lake, so arm and rod make one full turn. The wheel misses the area of the circle on which it only slides, ${dec(Math.PI * (A * A + B * B - 2 * B * C), 1)} squares.`
                      : ""
                    : i < n
                      ? "Lead the pin on, until it is back."
                      : `The two agree${dec(all, 1) === dec(size, 1) ? "" : " up to the last digit"}. (The travel is added up here in small steps, so the last digit may differ.) Now move the pole, but leave it outside the lake: the wheel rolls in another way, and ends at the same area.`}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>Arm {A}, rod {B}, wheel {C} from the elbow, in squares. Calculated for a shore of {n} short straight pieces.</p>
    </>
  );
}
