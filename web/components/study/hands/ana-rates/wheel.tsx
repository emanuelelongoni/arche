"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import "./rates.css";

const GIVEN = [
  { name: "a place and a push", p: 2, q: 3 },
  { name: "only let go", p: 4, q: 0 },
  { name: "only pushed", p: 0, q: -3 },
  { name: "neither", p: 0, q: 0 },
];
const [U, CX, CY, FLOOR] = [36, 230, 200, 412];
const X = (x: number) => CX + x * U;
const Y = (y: number) => CY - y * U;
/** At most two decimals, and none that are 0. */
const short = (v: number) => dec(v, 2).replace(/\.?0+$/, "");
const WIDEST = 5;

/** The arrow of place and velocity at the beginning, the wheel that it draws, and the shadow on the floor. q is v / ω. */
export default function Wheel() {
  const [{ p, q, w, turned }, put] = useState({ p: 2, q: 3, w: 1, turned: 0 });
  const set = (s: Partial<{ p: number; q: number; w: number; turned: number }>) => put((o) => ({ ...o, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const R = Math.hypot(p, q);
  const angle = Math.atan2(q, p) - (turned * Math.PI) / 180;
  const [x, y] = R ? [R * Math.cos(angle), R * Math.sin(angle)] : [0, 0];
  const T = (2 * Math.PI) / w;
  const t = (turned / 360) * T;
  /** The tip of the arrow, on halves, and never further out than the picture. */
  const tip = (a: number, b: number) => {
    const s = Math.min(1, WIDEST / (Math.hypot(a, b) || 1));
    const half = (v: number) => Math.trunc(v * s * 2 + Math.sign(v) * (s < 1 ? 0 : 0.5)) / 2;
    set({ p: half(a) || 0, q: half(b) || 0, turned: 0 });
  };
  return (
    <>
      <p>Pull the tip of the arrow: to the side goes the place at the beginning, upwards the velocity divided by ω. Then let the wheel turn.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p && g.q === q)} on={(i) => set({ p: GIVEN[i].p, q: GIVEN[i].q, turned: 0 })} label="A beginning" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 450" className="art art--square" role="group" aria-label={`A wheel of the radius ${dec(R)}, and its shadow on the floor at ${dec(x)}`}>
          <path className="guide" d={`M${X(-WIDEST)} ${CY}H${X(WIDEST)}M${CX} ${Y(WIDEST)}V${Y(-WIDEST)}`} />
          {R > 0 && <circle cx={CX} cy={CY} r={R * U} className="goal" />}
          <path className="axis" d={`M${X(-WIDEST) - 20} ${FLOOR}H${X(WIDEST) + 20}`} />
          {[-4, -2, 0, 2, 4].map((v) => (
            <g key={v}>
              <path className="axis" d={`M${X(v)} ${FLOOR}v6`} />
              <text x={X(v)} y={FLOOR + 28}>
                {dec(v, 0)}
              </text>
            </g>
          ))}
          {R > 0 && <path className="gap" d={`M${X(-R)} ${FLOOR}H${X(R)}`} />}
          <path className="guide" d={`M${X(x).toFixed(1)} ${Y(y).toFixed(1)}V${FLOOR}`} />
          <path className="hop hop-b" d={`M${CX} ${CY}L${X(x).toFixed(1)} ${Y(y).toFixed(1)}`} />
          <circle cx={X(x).toFixed(1)} cy={Y(y).toFixed(1)} r={6} className="dot-b" />
          <circle cx={X(x).toFixed(1)} cy={FLOOR} r={9} className="weight" />
          <path className="hop hop-a" d={`M${CX} ${CY}L${X(p)} ${Y(q)}`} />
          <Grip svg={svg} x={X(p)} y={Y(q)} now={p} min={-WIDEST} max={WIDEST} says={`place ${dec(p, 1)}, velocity divided by ω ${dec(q, 1)}`} kind="a" label="The tip of the arrow" move={(a, b) => tip((a - CX) / U, (CY - b) / U)} nudge={(d, upright) => tip(p + (upright ? 0 : d / 2), q + (upright ? d / 2 : 0))} />
        </svg>
        <div>
          <p>
            <i>ω</i> = <Scrub value={w} min={0.5} max={3} step={0.5} label="The number ω" show={short} on={(v) => set({ w: v })} />, so the beginning is the place {short(p)} with the velocity {short(q * w)}.
          </p>
          <label className="zoom">
            Turn it
            <input type="range" min={0} max={360} step={5} value={turned} aria-valuetext={`${turned} degrees, at the time ${dec(t)}`} onChange={(e) => set({ turned: clamp(Number(e.target.value), 0, 360) })} />
          </label>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {R === 0 ? (
              <>
                <p className="big">The arrow is 0. The weight rests, and there is no wheel to turn.</p>
                <p>Any angle would do, and no time is its smallest period.</p>
              </>
            ) : (
              <>
                <p className="big">
                  It swings out to {short(R)} on both sides, and is back after the time {dec(T)}.
                </p>
                <p>
                  {turned === 0
                    ? `The arrow is ${short(R)} long. The time comes from ω = ${short(w)} alone, and not from the arrow.`
                    : turned === 360
                      ? `One turn is over. The place is ${short(p)} again, and the velocity ${short(q * w)}.`
                      : `At the time ${dec(t)} the wheel has turned by ${turned}° clockwise. The shadow is at ${dec(x)}, with the velocity ${dec(w * y)}.`}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
