"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { dec } from "../numbers";
import { RING, byPairs, evenly, share } from "./ring-road";
import "./ring.css";

const [CX, CY, R] = [220, 200, 140];
const COUNTS = [5, 6, 7];
const WAVES = 9;
/** Cars to begin with: five of them, two of which overlap. */
const FIRST = [0, 1.25, 2, 3.5, 4.75];
/** Two digits, and none for a whole number. */
const short = (v: number) => dec(v).replace(".00", "");
const spot = (p: number, r = R) => {
  const a = (2 * Math.PI * p) / RING;
  return [CX + r * Math.sin(a), CY - r * Math.cos(a)].map((v) => Number(v.toFixed(1)));
};
const car = (p: number) => {
  const [x, y] = spot(p - 0.47);
  const [u, v] = spot(p + 0.47);
  return `M${x} ${y}A${R} ${R} 0 0 1 ${u} ${v}`;
};

/** The reader sets the cars. The sum of all overlaps is read pair by pair on the ring, and wave by wave in the bars. */
export default function Ring() {
  const [at, set] = useState(FIRST);
  const svg = useRef<SVGSVGElement>(null);
  const n = at.length;
  const put = (i: number, p: number) => set(at.map((q, j) => (j === i ? (((Math.round(p * 8) / 8) % RING) + RING) % RING : q)));
  const sum = byPairs(at);
  const extra = sum - n;
  const flat = (n * n) / RING;
  const free = extra < 1e-9;
  const bar = (v: number) => Number((v * 17).toFixed(1));
  return (
    <>
      <p>Move the cars along the road. How many shall there be?</p>
      <Choose names={COUNTS.map((c) => `${c} cars`)} at={COUNTS.indexOf(n)} on={(i) => set(COUNTS[i] === 5 ? FIRST : evenly(COUNTS[i]))} label="The number of cars" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 440 400" className="art art--square" role="group" aria-label={`A ring road of the length 6 with ${n} cars`}>
          <circle cx={CX} cy={CY} r={R} className="axis" />
          {at.map((p, i) => (
            <path key={i} d={car(p)} className="ring__car" />
          ))}
          {at.map((p, i) => {
            const [x, y] = spot(p);
            return (
              <Grip
                key={i}
                svg={svg}
                x={x}
                y={y}
                now={Number(p.toFixed(2))}
                kind="a"
                label={`Car ${i + 1}`}
                move={(u, v) => put(i, (Math.atan2(u - CX, CY - v) / (2 * Math.PI)) * RING)}
                nudge={(d) => put(i, p + d / 8)}
              />
            );
          })}
          <text x={CX} y={CY - 6}>
            length 6
          </text>
          <text x={CX} y={CY + 20}>
            each car 1
          </text>
        </svg>
        <svg viewBox="0 40 440 360" className="art art--square" role="img" aria-label="The same sum, wave by wave">
          <path d="M20 330H430" className="axis" />
          {Array.from({ length: WAVES }, (_, k) => {
            const v = share(at, k);
            const x = 34 + k * 44;
            return (
              <g key={k}>
                <rect x={x} y={330 - bar(v)} width={26} height={bar(v)} className={k ? "ring__wave" : "ring__flat"} />
                <text x={x + 13} y={354} className="num--pale">
                  {k}
                </text>
                {v > 0.095 && (
                  <text x={x + 13} y={322 - bar(v)}>
                    {dec(v, 1)}
                  </text>
                )}
              </g>
            );
          })}
          <text x={220} y={386}>
            how often the wave goes up and down on the ring
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          Pair by pair: {n} + {short(extra)} = {short(sum)}.
        </p>
        <p>
          The {n} counts each car with itself, and {short(extra)} is what different cars overlap, each pair counted twice. Wave by wave it is the same sum. The constant wave alone gives {n}² : 6 = {short(flat)}, and all the others together give {short(sum - flat)}.{" "}
          {n === 7
            ? "Since 8.17 is more than 7, some cars overlap wherever you put them."
            : free
              ? n === 6
                ? "No car overlaps another, and no wave but the constant one has anything left."
                : "No car overlaps another."
              : `Since ${short(flat)} is not more than ${n}, the count leaves room for ${n} cars that do not overlap.`}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(evenly(n))}>
          Spread them evenly
        </button>
      </p>
    </>
  );
}
