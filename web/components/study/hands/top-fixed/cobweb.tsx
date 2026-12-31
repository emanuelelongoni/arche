"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { orbit, rest } from "./near";

// all points of the way lie between 2.2 cos 2.2 and 2.2
const X = (x: number) => 180 + 115 * x;
const Y = (y: number) => 290 - 115 * y;
const LAST = 60;

/** A factor times the cosine, again and again, between the curve and the diagonal. */
export default function Cobweb() {
  const [a, setA] = useState(100);
  const [s, setS] = useState(20);
  const [n, setN] = useState(3);
  const f = (x: number) => (a / 100) * Math.cos(x);
  const { p, slope } = rest(a / 100);
  const o = orbit(f, s / 100, n);
  const web = "M" + o.slice(0, -1).map((x, i) => `${round(X(x))} ${round(Y(i ? x : 0))}V${round(Y(o[i + 1]))}H${round(X(o[i + 1]))}`).join("L");
  const size = Math.abs(slope);
  return (
    <>
      <p>
        The step takes <i>x</i> to <Scrub value={a} min={10} max={220} px={4} label="The factor before the cosine, in hundredths" show={(v) => dec(v / 100)} on={setA} /> · cos <i>x</i>. Start at <Scrub value={s} min={-100} max={200} px={3} label="The start, in hundredths" show={(v) => dec(v / 100)} on={(v) => (setS(v), setN(0))} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The curve meets the diagonal at about ${dec(p, 3)}, with a slope of about ${dec(slope, 3)}`}>
          <path className="axis" d={`M20 ${Y(0)}H440M${X(0)} 20V440`} />
          <path className="rl-dash" d={`M${X(-1.3)} ${Y(-1.3)}L${X(2.2)} ${Y(2.2)}`} />
          <path className="rl-a" d={graph(f, X, Y, -1.3, 2.2)} />
          {n > 0 && <path className="rl-b" d={web} style={{ strokeWidth: 1.5 }} />}
          <circle className="rl-dot--ink" cx={round(X(p))} cy={round(Y(p))} r={4.5} />
          <circle className="rl-dot--b" cx={round(X(o[n]))} cy={round(Y(0))} r={6} />
        </svg>
        <Said tall="15em">
          <p className="big">After {n === 1 ? "1 step" : `${n} steps`}: about {dec(o[n], 4)}</p>
          <p>
            The number that stays put is about {dec(p, 4)}. The slope there is about {dec(slope, 3)}.
          </p>
          <p>{size < 1 ? "The size of the slope is less than 1. Near this number each step makes an error that is not 0 smaller in size." : "The size of the slope is more than 1. Near this number each step makes an error that is not 0 larger in size. Start as close to it as you can."}{Math.abs(size - 1) < 0.02 && " But the size is close to 1, so this goes slowly."}</p>
          <p className="hands__acts">
            <Act on={() => setN(Math.min(LAST, n + 1))} off={n >= LAST}>
              Take a step
            </Act>
            <Act on={() => setN(n + 10)} off={n + 10 > LAST}>
              Take ten
            </Act>
            {n > 0 && <Act on={() => setN(0)}>Begin again</Act>}
          </p>
        </Said>
      </div>
      <p>Change the number before the cosine. Between which two values does the way stop coming in, and what does the slope do there? (On the axis: the present number. Black: the number that stays put. Dashed: the diagonal.) The computer rounds at each step. With a large factor these errors can grow, and after many steps even the digits shown can be wrong.</p>
    </>
  );
}
