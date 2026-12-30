"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { SLOW, orbit } from "./near";

const N = 60;
const X = (n: number) => 40 + n * 6.6;
const sup = ["", "", "²"];

/** The same orbit seen in two rulers: x itself, and one over a power of x. */
export default function Slow() {
  const [i, setI] = useState(0);
  const [s, setS] = useState(50);
  const { step, q, c, name } = SLOW[i];
  const o = orbit(step, s / 100, N);
  const u = o.map((x) => x ** -q);
  const top = Math.max(...u) * 1.05;
  const Y = (x: number) => 180 - 160 * x;
  const U = (v: number) => 420 - (200 * v) / top;
  const path = (y: number[]) => "M" + y.map((v, n) => `${round(X(n))} ${round(v)}`).join("L");
  return (
    <>
      <Choose names={SLOW.map((f) => f.name)} at={i} on={setI} label="The step" />
      <p>
        Start at <Scrub value={s} min={5} max={95} px={5} label="The start, in hundredths" show={(v) => dec(v / 100)} on={setS} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 440" className="art art--square" role="img" aria-label={`Above the orbit of ${name}, below the same orbit in the ruler 1/x${sup[q]}`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(N)}M${X(0)} ${Y(1)}V${Y(0)}M${X(0)} 420H${X(N)}M${X(0)} 220V420`} />
          <path className="rl-a" d={path(o.map(Y))} />
          <path className="rl-b" d={path(u.map(U))} />
          <text x={X(0) - 10} y={Y(1) + 14} textAnchor="end">x</text>
          <text x={X(0) - 8} y={236} textAnchor="end">u</text>
          <text x={X(N)} y={Y(0) + 20} textAnchor="end">60 steps</text>
        </svg>
        <Said tall="13em">
          <p className="big">After 60 steps: {dec(o[N], 4)}</p>
          <p>
            Below is the same orbit in the ruler <i>u</i> = 1/<i>x</i>{sup[q]}. The last step adds {dec(u[N] - u[N - 1], 3)} to it, the first one {dec(u[1] - u[0], 3)}.
          </p>
          <p>{q * c === 1 ? "In the long run each step adds nearly 1." : q * c === 2 ? "In the long run each step adds nearly 2." : "In the long run each step adds nearly ⅓."} Change the start. What does it change in the lower picture?</p>
        </Said>
      </div>
    </>
  );
}
