"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { gathered, pulse } from "./fields";

const X = (x: number) => 24 + 53 * x;
const [A, B] = [4, 5.5];

/** A pulse of light runs through a loop. The work of E round the loop and the flux of B through it, with c = 1. */
export default function Pulse() {
  const [k, setK] = useState(10);
  const at = 1 + k / 4;
  const E = (x: number) => pulse(x - at);
  const work = E(B) - E(A);
  const flux = gathered(B - at) - gathered(A - at);
  const say = (v: number) => signed(Number(v.toFixed(2)) || 0);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 330" className="art" role="img" aria-label={`The pulse is at ${at}, the loop lies between ${A} and ${B}`}>
          <path className="axis" d="M24 120H460" />
          <path className="rl-a" fill="none" d={graph(E, X, (v) => 120 - 88 * v, 0, 8.2)} />
          <text x={30} y={26} style={{ textAnchor: "start" }}>
            E, seen from above
          </text>
          <rect className="rl-thin" fill="none" x={X(A)} y={190} width={X(B) - X(A)} height={100} />
          {Array.from({ length: 28 }, (_, i) => 0.3 * i + 0.1).map((x) =>
            [205, 240, 275].map((y) => (E(x) > 0.02 ? <circle key={`${x} ${y}`} className="rl-dot" cx={round(X(x))} cy={y} r={round(6 * Math.sqrt(E(x)))} /> : null)),
          )}
          <rect className="rl-b" fill="none" x={X(A)} y={190} width={X(B) - X(A)} height={100} />
          {[A, B].map((x) => (E(x) > 0.02 ? <path key={x} className="rl-a" style={{ strokeWidth: 4 }} d={`M${round(X(x))} 290V${round(290 - 88 * E(x))}m-6 9l6 -9l6 9`} fill="none" /> : null))}
          <path className="rl-thin" d={`M${X(A)} 120V190M${X(B)} 120V190`} />
          <text x={30} y={318} style={{ textAnchor: "start" }}>
            B comes out of the page
          </text>
        </svg>
        <Said tall="13em">
          <p>
            The time is <Scrub value={k} min={0} max={24} label="The time" show={(v) => (v / 4).toFixed(2)} on={setK} />.
          </p>
          <p>The flux of B through the loop is {say(flux)}.</p>
          <p className="big">
            It changes at the rate {say(-work)}. The work of E round the loop is {say(work)}.
          </p>
          <p>{Math.abs(work) < 0.005 ? (flux > 0.005 ? "At this moment the flux is not changing." : "The pulse is not in the loop.") : work < 0 ? "More comes in than goes out." : "More goes out than comes in."}</p>
        </Said>
      </div>
      <p className="lab">The pulse moves to the right with the speed 1. The dots are larger where B is stronger. The upright arrows are E at the two sides of the loop.</p>
    </>
  );
}
