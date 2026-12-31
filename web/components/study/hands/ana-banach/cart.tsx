"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { clamp, dec } from "../numbers";
import { arrive, drive } from "./near";

const N = 10;
const X = (t: number) => 20 + 420 * t;
const START = [6, 6, 6, 0, 0, 0, 0, -6, -6, -6];

/** A cart, one second, and a plan of ten pieces: one metre, and at rest at the end. */
export default function Cart() {
  const svg = useRef<SVGSVGElement>(null);
  const [plan, setPlan] = useState(START);
  const way = drive(plan);
  const end = way[N];
  const most = Math.max(...plan.map(Math.abs));
  // Only rounding in the last places is forgiven.
  const there = Math.abs(end.x - 1) < 1e-9 && Math.abs(end.v) < 1e-9;
  const close = !there && Math.abs(end.x - 1) < 0.0005 && Math.abs(end.v) < 0.005;
  const best = plan.every((w, i) => Math.abs(w - (i < N / 2 ? 4 : -4)) < 1e-9);
  // The button can ask for more than 9 newton. Then the scale grows with the plan.
  const top = Math.max(9, most);
  const Y = (w: number) => 130 - (117 * w) / top;
  const cart = 20 + 340 * end.x;
  const beyond = cart < 6 ? -1 : cart > 448 ? 1 : 0;
  const peak = `${Math.abs(most * 100 - Math.round(most * 100)) < 1e-6 ? "" : "about "}${dec(most, 2)}`;
  const put = (i: number, w: number) => setPlan((p) => p.map((v, j) => (j === i ? clamp(Math.round(2 * w) / 2, -top, top) : v)));
  return (
    <>
      <p>Pull the ten points up or down. Each is the force during a tenth of a second.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The plan needs ${peak} newton and brings the cart to ${dec(end.x, 3)} metres with the velocity ${dec(end.v, 2)}.`}>
          <path className="rl-dash" d={`M20 ${Y(4)}H440M20 ${Y(-4)}H440`} />
          <path className="axis" d={`M20 ${Y(0)}H440`} />
          {plan.map((w, i) => (
            <rect key={i} className={w < 0 ? "rl-wash--b" : "rl-wash"} x={X(i / N) + 2} y={round(Math.min(Y(w), Y(0)))} width={420 / N - 4} height={round(Math.abs(Y(w) - Y(0)))} />
          ))}
          {plan.map((w, i) => (
            <Grip key={i} svg={svg} x={X((i + 0.5) / N)} y={Y(w)} now={w} min={-top} max={top} says={`${dec(w, 2)} newton`} kind={w < 0 ? "b" : "a"} label={`The force in the tenth number ${i + 1}`} move={(_, y) => put(i, ((130 - y) * top) / 117)} nudge={(d) => put(i, w + d / 2)} />
          ))}
          <path className="axis" d="M20 320H440M20 312V328M360 306V334" />
          <text x="360" y="298">1 m</text>
          {beyond ? (
            <path className="rl-dot--b" d={beyond < 0 ? "M4 311L18 303V319Z" : "M456 311L442 303V319Z"} />
          ) : (
            <rect className={there ? "rl-dot" : "rl-dot--b"} x={round(cart - 14)} y="304" width="28" height="13" rx="3" />
          )}
        </svg>
        <Said tall="18em">
          <p className="big">{there ? `It arrives. The greatest force is ${peak} newton.` : close ? "Nearly, but not exactly." : "It does not arrive yet."}</p>
          <p>
            After one second it is {there || close ? "" : "about "}{dec(end.x, 3)} metres further on, and its velocity is {there || close ? "" : "about "}{dec(end.v, 2)} metres per second. It should be 1 and 0{close ? ", and these numbers are rounded" : ""}. {beyond ? "The arrow says that the cart is outside the picture." : ""}
          </p>
          <p>The dashed lines are at 4 newton. {there ? (best ? "This is the plan from the text." : "Can you arrive and stay between the lines all the time?") : "The button finds a plan that arrives. Among all of them it takes the one with the smallest sum of the squares of the ten changes."}</p>
          <p className="hands__acts">
            <Act on={() => setPlan(arrive(plan))} off={there}>
              Make it arrive
            </Act>
            <Act on={() => setPlan(START)}>Start again</Act>
          </p>
        </Said>
      </div>
    </>
  );
}
