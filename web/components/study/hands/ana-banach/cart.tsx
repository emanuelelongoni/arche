"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { clamp, dec } from "../numbers";
import { arrive, drive } from "./near";

const N = 10;
const X = (t: number) => 20 + 420 * t;
const Y = (w: number) => 130 - 13 * w;
const START = [6, 6, 6, 0, 0, 0, 0, -6, -6, -6];

/** A cart, one second, and a plan of ten pieces: one metre, and at rest at the end. */
export default function Cart() {
  const svg = useRef<SVGSVGElement>(null);
  const [plan, setPlan] = useState(START);
  const way = drive(plan);
  const end = way[N];
  const most = Math.max(...plan.map(Math.abs));
  const there = Math.abs(end.x - 1) < 0.0005 && Math.abs(end.v) < 0.0005;
  const put = (i: number, w: number) => setPlan((p) => p.map((v, j) => (j === i ? clamp(Math.round(2 * w) / 2, -9, 9) : v)));
  return (
    <>
      <p>Pull the ten points up or down. Each is the force during a tenth of a second.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The plan needs ${dec(most, 2)} newton and brings the cart to ${dec(end.x, 3)} metres with the speed ${dec(end.v, 2)}.`}>
          <path className="rl-dash" d={`M20 ${Y(4)}H440M20 ${Y(-4)}H440`} />
          <path className="axis" d={`M20 ${Y(0)}H440`} />
          {plan.map((w, i) => (
            <rect key={i} className={w < 0 ? "rl-wash--b" : "rl-wash"} x={X(i / N) + 2} y={round(Math.min(Y(w), Y(0)))} width={420 / N - 4} height={round(Math.abs(Y(w) - Y(0)))} />
          ))}
          {plan.map((w, i) => (
            <Grip key={i} svg={svg} x={X((i + 0.5) / N)} y={Y(w)} now={w} min={-9} max={9} says={`${dec(w, 2)} newton`} kind={w < 0 ? "b" : "a"} label={`The force in the tenth number ${i + 1}`} move={(_, y) => put(i, (130 - y) / 13)} nudge={(d) => put(i, w + d / 2)} />
          ))}
          <path className="axis" d="M20 320H440M20 312V328M360 306V334" />
          <text x="360" y="298">1 m</text>
          <rect className={there ? "rl-dot" : "rl-dot--b"} x={round(clamp(20 + 340 * end.x, 0, 448) - 14)} y="304" width="28" height="13" rx="3" />
        </svg>
        <Said tall="15em">
          <p className="big">{there ? `It arrives, with at most ${dec(most, 2)} newton.` : "It does not arrive yet."}</p>
          <p>
            After one second it has gone {dec(end.x, 3)} metres, and its speed is {dec(end.v, 2)} metres per second. It should be 1 and 0.
          </p>
          <p>The dashed lines are at 4 newton. {there ? (most < 4.0005 ? "This is the plan from the text." : "Can you arrive and stay between the lines all the time?") : "The button changes your plan as little as possible, so that it does what it should."}</p>
          <p>
            <Act on={() => setPlan(arrive(plan))} off={there}>
              Make it arrive
            </Act>{" "}
            <Act on={() => setPlan(START)}>Start again</Act>
          </p>
        </Said>
      </div>
    </>
  );
}
