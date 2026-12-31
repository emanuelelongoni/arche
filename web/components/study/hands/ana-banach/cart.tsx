"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { clamp, dec } from "../numbers";
import { MOST, type Plan, arrive, beyond as tooMuch, drive, near, put, whole } from "./near";

const N = 10;
const X = (t: number) => 20 + 420 * t;
const START = whole([6, 6, 6, 0, 0, 0, 0, -6, -6, -6]);
const size = (a: bigint) => (a < 0n ? -a : a);
/** A fraction with two decimals, and "about" if these are not all of it. */
const about = (a: bigint, b: bigint) => `${(100n * a) % b ? "about " : ""}${dec(near(a, b), 2)}`;

/** A cart, one second, and a plan of ten pieces: one metre, and at rest at the end. */
export default function Cart() {
  const svg = useRef<SVGSVGElement>(null);
  const [exact, setPlan] = useState<Plan>(START);
  const plan = exact.n.map((w) => near(w, exact.d));
  const end = drive(exact);
  const [x, v, there] = [near(end.x, end.below), near(end.v, end.below), end.there];
  const most = exact.n.map(size).reduce((a, b) => (a > b ? a : b));
  const close = !there && Math.abs(x - 1) < 0.0005 && Math.abs(v) < 0.005;
  const best = exact.n.every((w, i) => w === (i < N / 2 ? 4n : -4n) * exact.d);
  // The button can ask for more than 9 newton. Then the scale grows with the plan, but not without end.
  const next = arrive(exact);
  const full = tooMuch(next);
  const top = Math.max(9, near(most, exact.d));
  const Y = (w: number) => 130 - (117 * w) / top;
  const cart = 20 + 340 * x;
  const beyond = cart < 6 ? -1 : cart > 448 ? 1 : 0;
  const rest = most - 4n * exact.d;
  const peak = rest && Math.abs(near(rest, exact.d)) < 0.005 ? `just ${rest > 0n ? "above" : "below"} 4` : about(most, exact.d);
  const set = (i: number, w: number) => setPlan((p) => put(p, i, clamp(Math.round(2 * w), -Math.floor(2 * top), Math.floor(2 * top))));
  return (
    <>
      <p>Pull the ten points up or down. Each is the force during a tenth of a second.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The plan needs ${peak} newton. ${there ? "The cart stands still at 1 metre at the end." : `It brings the cart to about ${dec(x, 3)} metres with a velocity of about ${dec(v, 2)}.${close ? " This is near to the aim, but it is not reached." : ""}`}`}>
          <path className="rl-dash" d={`M20 ${Y(4)}H440M20 ${Y(-4)}H440`} />
          <path className="axis" d={`M20 ${Y(0)}H440`} />
          {plan.map((w, i) => (
            <rect key={i} className={w < 0 ? "rl-wash--b" : "rl-wash"} x={X(i / N) + 2} y={round(Math.min(Y(w), Y(0)))} width={420 / N - 4} height={round(Math.abs(Y(w) - Y(0)))} />
          ))}
          {plan.map((w, i) => (
            <Grip key={i} svg={svg} x={X((i + 0.5) / N)} y={Y(w)} now={w} min={-top} max={top} says={`${about(exact.n[i], exact.d)} newton`} kind={w < 0 ? "b" : "a"} label={`The force in the tenth number ${i + 1}`} move={(_, y) => set(i, ((130 - y) * top) / 117)} nudge={(d) => set(i, w + d / 2)} />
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
            After one second it is {there ? "" : "about "}{dec(x, 3)} metres further on, and its velocity is {there ? "" : "about "}{dec(v, 2)} metres per second. It should be 1 and 0. {beyond ? "The arrow says that the cart is outside the picture." : ""}
          </p>
          <p>The dashed lines are at 4 newton. {there ? (best ? "This is the plan from the text." : "Can you arrive and stay between the lines all the time?") : full ? `The button would need a force of more than ${MOST} newton here, too much for this picture. Pull the points back, or start again.` : "The button finds a plan that arrives. Among all of them it takes the one with the smallest sum of the squares of the ten changes."}</p>
          <p className="hands__acts">
            <Act on={() => setPlan(next)} off={there || full}>
              Make it arrive
            </Act>
            <Act on={() => setPlan(START)}>Start again</Act>
          </p>
        </Said>
      </div>
    </>
  );
}
