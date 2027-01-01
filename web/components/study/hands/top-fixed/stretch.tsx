"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { stretched } from "./near";

const X = (t: number) => 230 + 190 * t;
const Y = (y: number) => 420 - 38 * y;

/** The distance from 1 after n square roots, multiplied by 2·4ⁿ, for all starts at once. */
export default function Stretch() {
  const [n, setN] = useState(0);
  const [t, setT] = useState(0);
  const now = stretched(t / 100, n);
  const angle = Math.acos(t / 100);
  return (
    <>
      <p>
        Take <Scrub value={n} min={0} max={8} px={20} label="The number of steps" on={setN} /> {n === 1 ? "step" : "steps"} from the start <i>t</i> = <Scrub value={t} min={-100} max={100} px={3} label="The start" show={(v) => dec(v / 100)} on={setT} />, and multiply the distance from 1 by {2 * 4 ** n}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 450" className="art art--square" role="img" aria-label={`The stretched distance for all starts after ${n} steps`}>
          <path className="axis" d={`M${X(-1.05)} ${Y(0)}H${X(1.05)}M${X(0)} ${Y(0)}V${Y(10.4)}`} />
          <path className="rl-dash" d={graph((v) => Math.acos(v) ** 2, X, Y, -1, 1, 400)} />
          <path className="rl-a" d={graph((v) => stretched(v, n), X, Y, -1, 1, 400)} />
          <circle className="rl-dot--b" cx={round(X(t / 100))} cy={round(Y(now))} r={6.5} />
          <text x={X(1)} y={Y(0) + 22} textAnchor="end">t</text>
        </svg>
        <Said tall="13em">
          <p className="big">{dec(now, 4)}</p>
          <p>
            The dashed curve is the square of the angle whose cosine is <i>t</i>. At this start it is {dec(angle ** 2, 4)}.
          </p>
          <p>{n === 0 ? "Without a step one sees a straight line. Take one step after the other." : n < 4 ? "The greatest vertical gap between the two curves, at the left end, is divided by about 3.1 in the first step, by about 3.8 in the second, and by nearly four in each later one." : "The two curves can hardly be told apart any more."}</p>
        </Said>
      </div>
    </>
  );
}
