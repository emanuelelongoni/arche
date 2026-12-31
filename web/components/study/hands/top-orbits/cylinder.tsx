"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { carried } from "./walk";

const STEPS = [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100, 200, 500, 1000, 5000, 10000, 100000];
const at = (s: number, a: number) => [230 + 165 * Math.sin(2 * Math.PI * a), 330 - 235 * s + 42 * Math.cos(2 * Math.PI * a)];
const ring = (s: number) => `M${at(s, 0).map(round).join(" ")}${Array.from({ length: 72 }, (_, i) => `L${at(s, (i + 1) / 72).map(round).join(" ")}`).join("")}`;

/** A point sinks towards the rim of a cylinder and is carried round by smaller and smaller parts of a turn. The lengths of its steps tend to zero. */
export default function Cylinder() {
  const [i, setI] = useState(3);
  const n = STEPS[i];
  const h = carried(n);
  const shown = Math.min(n, 400);
  const pts = Array.from({ length: shown + 1 }, (_, k) => at(1 / (k + 1), carried(k)));
  const now = at(1 / (n + 1), h);
  return (
    <>
      <p>
        After <Scrub value={i} min={0} max={STEPS.length - 1} px={18} label="The number of steps" show={(v) => STEPS[v].toLocaleString("en-US")} on={setI} /> {n === 1 ? "step" : "steps"}
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label={`A cylinder, and the point after ${n} steps`}>
          <path className="rl-thin" d={`${ring(1)}${ring(0)}M65 95V330M395 95V330`} />
          {pts.map(([x, y], k) => (
            <circle key={k} className="rl-dot--a" cx={round(x)} cy={round(y)} r={k < 30 ? 3.8 : 2} />
          ))}
          <circle className="rl-dot--b" cx={round(now[0])} cy={round(now[1])} r={7} />
        </svg>
        <Said tall="13em">
          <p className="big">The next step is {n < 1000 ? dec(1 / (n + 1), 3) : (1 / (n + 1)).toFixed(6)} of a turn.</p>
          <p>
            The point is at the height {n < 1000 ? dec(1 / (n + 1), 3) : (1 / (n + 1)).toFixed(6)}. It has been carried round {dec(h, 2)} times.
          </p>
          <p>{h < 4 ? "Will it come round again? Go on." : h < 9 ? "How many steps does each new round cost? Compare the last rounds." : "The seventh, the eighth and the ninth round took 389, 1,058 and 2,876 steps. The ratios 1,058/389 and 2,876/1,058 both round to 2.72. But no round is the last."}</p>
          <p>All heights and parts of a turn shown here are rounded.</p>
          <p className="hands__acts">
            <Act on={() => setI(STEPS.length - 1)}>Jump far ahead</Act>
          </p>
        </Said>
      </div>
    </>
  );
}
