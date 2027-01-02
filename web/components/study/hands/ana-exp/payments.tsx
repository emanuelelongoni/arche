"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import { coins, last, type Point } from "./growing";
import "../set-complex/complex.css";
import "./growing.css";

const [W, H] = [520, 430];
const TIMES = [1, Math.PI, 2 * Math.PI];
const STEPS = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 36, 50, 100, 365, 1000];

/** Imaginary interest, paid n times: every payment is laid on at a right angle. */
export default function Payments() {
  const [k, pay] = useState(1);
  const [when, choose] = useState(0);
  const [n, t] = [STEPS[k], TIMES[when]];
  const way = coins(t, n);
  const all = [...way, [0, 0] as Point, [-1.05, -1.05] as Point, [1.05, 1.05] as Point];
  const [x0, x1, y0, y1] = [Math.min(...all.map((p) => p[0])), Math.max(...all.map((p) => p[0])), Math.min(...all.map((p) => p[1])), Math.max(...all.map((p) => p[1]))];
  const s = Math.min((W - 40) / (x1 - x0), (H - 40) / (y1 - y0));
  const at = ([x, y]: Point): [number, number] => [round(W / 2 + (x - (x0 + x1) / 2) * s), round(H / 2 - (y - (y0 + y1) / 2) * s)];
  const o = at([0, 0]);
  const end = last(t, n);
  const angle = (a: number) => `${dec(a, 3)} (${dec((a * 180) / Math.PI, 1)}°)`;
  const goal = [`${dec(1, 0)} year`, "π years", "2π years"][when];
  return (
    <>
      <p>
        In this time the bank pays <Scrub value={k} min={0} max={STEPS.length - 1} px={16} label="How many payments" show={(v) => String(STEPS[v])} on={pay} /> {n === 1 ? "time" : "times"}.
      </p>
      <Choose names={["1 year", "π years", "2π years"]} at={when} on={choose} label="How long" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The coin after each payment, and the circle with radius 1">
          <path className="rl-thin" d={`M0 ${o[1]}H${W}M${o[0]} 0V${H}`} />
          {n <= 50 && way.slice(1).map((p, i) => <path key={i} className="gr-tri" d={`M${o.join(" ")}L${at(way[i]).join(" ")}L${at(p).join(" ")}Z`} />)}
          <circle className="rl-dash" cx={o[0]} cy={o[1]} r={round(s)} />
          <path className="rl-a" d={`M${way.map((p) => at(p).join(" ")).join("L")}`} />
          <Arrow from={o} to={at(way[n])} kind="b" />
        </svg>
        <Said tall="13em">
          <p className="big">Length {dec(end.length, 3)}, angle {angle(end.angle)}.</p>
          <p>
            A point that ran on the circle with the speed 1 would have the angle {angle(t)} after {goal}.
          </p>
          <p>
            {n === 1
              ? "One payment only: the interest is one long step straight upwards."
              : end.length > 1.2
                ? "The coin still becomes longer, because the interest is laid on in long straight steps."
                : end.length > 1.01
                  ? k === STEPS.length - 1
                    ? "More payments do not fit into this picture. What would the length become with more and more of them in the same time?"
                    : "The way comes closer to the circle. Pay more often."
                  : "The steps are short now, and the coin does not get off the circle by more than a hundredth."}
          </p>
        </Said>
      </div>
    </>
  );
}
