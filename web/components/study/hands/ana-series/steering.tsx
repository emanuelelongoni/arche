"use client";

import { useMemo, useRef, useState } from "react";
import { Grip } from "../kit";
import { about, clamp, dec } from "../numbers";
import { steer } from "./orders";
import "./series.css";

const [L, S, B, U, SHOWN] = [50, 840, 330, 75, 120];
const Y = (v: number) => B - 90 - v * U;

/** The reader names an amount, in tenths from -1 to 3, and the same payments lead there. */
export default function Steering() {
  const [t, set] = useState(20);
  const svg = useRef<SVGSVGElement>(null);
  const goal = t / 10;
  const { terms, sums } = useMemo(() => steer(goal, 5000), [goal]);
  const put = (v: number) => set(clamp(Math.round(v * 10), -10, 30));
  const runs: number[] = [];
  terms.forEach((d, i) => (i && d > 0 === terms[i - 1] > 0 ? runs[runs.length - 1]++ : runs.push(1)));
  const first = terms[0] > 0;
  const said = runs.slice(0, 6).map((r, i) => `${r} ${(i % 2 === 0) === first ? "in" : "out"}`);
  const X = (i: number) => L + (i / SHOWN) * S;
  const way = sums.slice(0, SHOWN + 1).map((v, i) => `${i ? `H${X(i).toFixed(1)}V` : `M${X(0)} `}${Y(v).toFixed(1)}`).join("");
  return (
    <>
      <p>Pull the line to the amount that your friend wants to have in the end.</p>
      <svg ref={svg} viewBox="0 0 960 350" className="art" role="group" aria-label={`The way to ${dec(goal, 1)}`}>
        <path className="axis" d={`M${L} ${Y(0)}H${L + S}`} />
        <path className="goal" d={`M${L} ${Y(goal)}H${L + S}`} />
        <path className="hop hop-a" d={way} />
        <text x={L - 12} y={Y(0) + 6} textAnchor="end">0</text>
        <Grip svg={svg} x={L + S + 24} y={Y(goal)} now={goal} min={-1} max={3} kind="b" label="The amount in the end" move={(_, y) => put((Y(0) - y) / U)} nudge={(d) => put((t + d) / 10)} />
      </svg>
      <p className="cap">The first {SHOWN} payments, from left to right.{runs.slice(0, 6).reduce((a, b) => a + b, 0) > SHOWN ? " What is named below goes on beyond them." : ""}</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>The way begins with {said.join(", ")}, and so on.</p>
        <p className="big">After {SHOWN} payments your friend has {about(sums[SHOWN], 3)}, after 5000 {about(sums[5000], 4)}.</p>
        <p>The goal is {dec(goal, 1)}. The rule looks at the exact amount, not at the rounded one. {goal >= 2.5 ? "The way up is long, for the payments become small. But their supply never ends." : goal < 0 ? "Here your friend gives back first, and only then takes." : "The same payments as yours, each of them once, only in another order."}</p>
      </div>
    </>
  );
}
