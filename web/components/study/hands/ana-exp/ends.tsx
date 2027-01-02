"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { graph, round, Said } from "../ana-shared/plot";
import "./growing.css";

const [W, H, X0, Y0, SX, SY] = [560, 360, 24, 312, 58, 138];
const X = (x: number) => round(X0 + x * SX);
const Y = (y: number) => round(Y0 - y * SY);
const [LOW, END] = [0.5, 9];

/** A number with n decimals if these are all that it has, and otherwise with more and the word "about". */
const told = (v: number, n: number, more: number) => (Math.abs(v * 10 ** n - Math.round(v * 10 ** n)) < 1e-6 ? dec(v, n) : `about ${dec(v, more)}`);

/** A piece of the area under 1/x. The left end carries the whole piece with it, stretched and pressed; the right end changes it. */
export default function Ends() {
  const [[p, k], set] = useState<[number, number]>([1, 2]); // the left end, and how many times as far from 0 the right end is
  const svg = useRef<SVGSVGElement>(null);
  const q = p * k;
  const area = Math.log(k);
  const left = (v: number) => set([clamp(Math.round(v * 20) / 20, LOW, Math.min(4, Math.floor((END / k) * 20 + 1e-9) / 20)), k]);
  const right = (v: number) => set([p, clamp(Math.round(v * 100) / 100, p + 0.05, END) / p]);
  const cuts = [0, 1, 2, 3, 4].map((i) => p * k ** (i / 4));
  return (
    <>
      <p>Pull the right ring until the area is as near to 1 as you can get it. Then pull the left ring: it takes the whole piece along, stretched to the side and pressed down.</p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="A piece of the area under the curve 1/x">
          <path className="rl-wash" d={`${graph((x) => 1 / x, X, Y, p, q, 80)}V${Y(0)}H${X(p)}Z`} />
          <path className="rl-pale" d={cuts.map((c) => `M${X(c)} ${Y(0)}V${Y(1 / c)}`).join("")} />
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(9.2)}M${X(0)} ${Y(0)}V${Y(2.2)}`} />
          <path className="rl-a" d={graph((x) => 1 / x, X, Y, 0.455, 9.2, 200)} />
          {[1, 2, 3, 4, 5, 6, 7, 8, 9].map((i) => (
            <text key={i} x={X(i)} y={Y(0) + 38}>
              {i}
            </text>
          ))}
          <Grip svg={svg} x={X(p)} y={Y(0)} now={p} min={LOW} max={4} says={dec(p)} kind="a" label="The left end, with the whole piece" move={(u) => left((u - X0) / SX)} nudge={(d) => left(p + d * 0.05)} />
          <Grip svg={svg} x={X(q)} y={Y(0)} now={q} min={p} max={END} says={told(q, 2, 5)} kind="b" label="The right end" move={(u) => right((u - X0) / SX)} nudge={(d) => right(q + d * 0.01)} />
        </svg>
        <Said tall="11em">
          <p className="big">Area {dec(area, 3)}</p>
          <p>
            From {dec(p)} to {told(q, 2, 5)}. The right end is {told(k, 2, 5)} times as far from 0 as the left one.
          </p>
          <p>{Math.abs(area - 1) < 0.0045 ? `The area is 1 up to less than 0.0045. Now ${p > 1 ? "move the left end again" : "move the left end"}, and watch the factor.` : END / p < Math.E ? "From here the curve on the paper is too short for the area 1. Bring the left end back to 1." : "The four slices are equally large, though the first is the narrowest and the highest."}</p>
        </Said>
      </div>
    </>
  );
}
