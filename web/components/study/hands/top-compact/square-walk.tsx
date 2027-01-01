"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { at, corners, digits } from "./walk";
import "./square-walk.css";

const [SX, SY, S] = [195, 12, 250];
const [TX, TY, TW] = [50, 306, 540];
const Q = 540;
const STAGES = [1, 2, 3, 4, 6];
const point = ([x, y]: [number, number]) => `${(SX + S * x).toFixed(1)} ${(SY + S * (1 - y)).toFixed(1)}`;
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/** The walk through the square: the straight walks for the first few digits, and the place of the full walk at a chosen time, up to rounding. */
export default function SquareWalk() {
  const [stage, setStage] = useState(3);
  const [p, setP] = useState(135);
  const svg = useRef<SVGSVGElement>(null);
  const n = STAGES[stage];
  const walk = corners(n);
  const whole = 3 ** n;
  const { place, gap } = at(p, Q);
  const g = gcd(p, Q) || 1;
  const time = p === 0 ? "0" : p === Q ? "1" : `${p / g}/${Q / g}`;
  const move = (v: number) => setP(clamp(Math.round(v), 0, Q));
  const passed = walk.filter((c) => c.t / whole <= p / Q);
  return (
    <>
      <p>Pull the time. The thin line joins the places known from the first digits. The point shows where the full walk is, so it can lie off this line.</p>
      <Choose names={STAGES.map((s) => (s === 1 ? "1 digit" : `${s} digits`))} at={stage} on={setStage} label="How many digits are used" />
      <svg ref={svg} viewBox="0 0 640 340" className="art walk" role="group" aria-label="A walk through a square, and the line of time below it">
        <rect className="field" x={SX} y={SY} width={S} height={S} />
        <path className="way" d={`M${walk.map((c) => point(c.place)).join("L")}`} />
        <path className="way way--done" d={`M${[...passed.map((c) => point(c.place)), ...(digits(p, Q, n).includes(1) ? [point(place)] : [])].join("L")}`} />
        <circle className="here" cx={SX + S * place[0]} cy={SY + S * (1 - place[1])} r={7} />
        <path className="guide" d={`M${TX} ${TY}H${TX + TW}`} />
        {walk.map((c, i) => (i % 2 ? null : <path key={c.t} className="times" d={`M${TX + (TW * c.t) / whole} ${TY}H${TX + (TW * walk[i + 1].t) / whole}`} />))}
        <text x={TX} y={TY + 28} textAnchor="middle">
          0
        </text>
        <text x={TX + TW} y={TY + 28} textAnchor="middle">
          1
        </text>
        <Grip svg={svg} x={TX + (TW * p) / Q} y={TY} now={p} min={0} max={Q} says={time} kind="b" label="The time" move={(x) => move(((x - TX) / TW) * Q)} nudge={(d) => move(p + d * 5)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          {time === "0" || time === "1" ? `Time ${time}` : `Time ${time} = 0.${digits(p, Q, 8).join("")}…`}: x ≈ {dec(place[0], 3)}, y ≈ {dec(place[1], 3)}.
        </p>
        <p>{gap ? "The digit 1 occurs. The time lies in a gap, and one walks straight." : "There are only the digits 0 and 2. They say where to be."}</p>
      </div>
    </>
  );
}
