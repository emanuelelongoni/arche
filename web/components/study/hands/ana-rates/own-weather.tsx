"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { state, states, weights } from "./memory";
import "./rates.css";

const GIVEN = [
  { name: "one hot day", b: [4, 4, 24, 4, 4, 4], start: 4 },
  { name: "it turns warm", b: [2, 2, 2, 20, 20, 20], start: 2 },
  { name: "up and down", b: [24, 0, 24, 0, 24, 0], start: 12 },
  { name: "always 10 degrees", b: [10, 10, 10, 10, 10, 10], start: 26 },
];
const HALVES = [0.25, 0.5, 1, 2, 4, 8, 16];
const N = 6;
const [L, U, FLOOR, D] = [46, 64, 226, 7];
const X = (t: number) => L + t * U;
const Y = (v: number) => FLOOR - v * D;
const [MIN, MAX] = [0, 30];
const degree = (v: number) => clamp(Math.round(v), MIN, MAX);
const percent = (w: number) => (w > 0 && w < 0.005 ? "less than 1" : w < 1 && w > 0.995 ? "more than 99" : String(Math.round(w * 100)));

/** The reader's own week outside, a room that follows it, and what each day weighs at the end. */
export default function OwnWeather() {
  const [{ b, start, half }, put] = useState({ b: GIVEN[0].b, start: GIVEN[0].start, half: 1 });
  const svg = useRef<SVGSVGElement>(null);
  const setB = (i: number, v: number) => put((o) => ({ ...o, b: o.b.map((w, k) => (k === i ? degree(v) : w)) }));
  const setStart = (v: number) => put((o) => ({ ...o, start: degree(v) }));
  const all = states(b, start, half);
  const end = all[N];
  const w = weights(N, half);
  const curve = Array.from({ length: 181 }, (_, i) => (i * N) / 180).map((t) => `${X(t).toFixed(1)} ${Y(state(b, start, half, t)).toFixed(1)}`);
  const known = [start, ...b];
  const [low, high] = [Math.min(...known), Math.max(...known)];
  const heaviest = w.indexOf(Math.max(...w));
  const most = heaviest === 0 ? "the beginning" : heaviest === N ? "the last day" : `day ${heaviest}`;
  return (
    <>
      <p>
        Six days outside. Pull each day to the temperature you want, and the open point to the temperature of the room at the beginning. The gap halves in <Scrub value={HALVES.indexOf(half)} min={0} max={HALVES.length - 1} px={26} label="The halving time in days" show={(i) => String(HALVES[i]).replace("0.25", "¼").replace("0.5", "½")} on={(i) => put((o) => ({ ...o, half: HALVES[i] }))} /> {half <= 1 ? "day" : "days"}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.start === start && g.b.every((v, i) => v === b[i]))} on={(i) => put({ b: GIVEN[i].b, start: GIVEN[i].start, half })} label="A week to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The temperature outside on six days, ${b.join(", ")} degrees, and the temperature of a room that follows`}>
          <path className="axis" d={`M${L} ${FLOOR}H${X(N) + 14}`} />
          {[10, 20, 30].map((v) => (
            <g key={v}>
              <path className="guide" d={`M${L} ${Y(v)}H${X(N)}`} opacity={0.6} />
              <text x={22} y={Y(v) + 6}>
                {v}
              </text>
            </g>
          ))}
          <text x={22} y={FLOOR + 6}>
            0
          </text>
          {b.map((v, i) => (
            <path key={i} className="beside" d={`M${X(i)} ${Y(v)}H${X(i + 1)}`} />
          ))}
          <path className="law" d={`M${curve.join("L")}`} />
          <text x={L} y={FLOOR + 32} style={{ textAnchor: "start" }}>
            weights at the end
          </text>
          {w.map((p, i) => {
            const tall = Math.max(p > 0 ? 1 : 0, p * 60);
            return <rect key={i} className={i ? "under" : "weight"} x={i ? X(i - 1) + 4 : 14} y={(338 - tall).toFixed(1)} width={i ? U - 8 : 26} height={tall.toFixed(1)} />;
          })}
          <path className="axis" d={`M10 338H${X(N) + 14}`} />
          <circle cx={X(N)} cy={Y(end).toFixed(1)} r={7} className="weight" />
          <Grip svg={svg} x={L} y={Y(start)} now={start} min={MIN} max={MAX} says={`${start} degrees`} kind="a" label="The room at the beginning" move={(_, y) => setStart((FLOOR - y) / D)} nudge={(d) => setStart(start + d)} />
          {b.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i) + U / 2} y={Y(v)} now={v} min={MIN} max={MAX} says={`${v} degrees`} kind="b" label={`Outside on day ${i + 1}`} move={(_, y) => setB(i, (FLOOR - y) / D)} nudge={(d) => setB(i, v + d)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">At the end the room has {dec(end, 1)} degrees.</p>
          <p>
            In this average the beginning weighs {percent(w[0])} percent, and the last day {percent(w[N])}. The largest single weight is that of {most}.
          </p>
          <p>{low === high ? `Everything was ${low} degrees, so nothing happens.` : `The room was never colder than ${low} and never warmer than ${high} degrees, whatever the halving time.`}</p>
        </div>
      </div>
    </>
  );
}
