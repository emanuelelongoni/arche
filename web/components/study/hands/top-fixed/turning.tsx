"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { orbit } from "./near";

const KINDS: [string, number][] = [
  ["(1 − s)(−y, x)", 1],
  ["(1 + s)(−y, x)", -1],
  ["(−y, x)", 0],
];
const X = (x: number) => 230 + 200 * x;
const Y = (y: number) => 230 - 200 * y;

/** Three steps with the same quarter turn as their linear part. The distance from the origin tells them apart. */
export default function Turning() {
  const [i, setI] = useState(0);
  const [s, setS] = useState(50);
  const [n, setN] = useState(4);
  const c = KINDS[i][1];
  const o = orbit(([x, y]) => {
    const k = 1 - c * (x * x + y * y);
    return Math.hypot(x, y) > 1e6 ? [x, y] : [-y * k, x * k];
  }, [s / 100, 0], n);
  const r = o.map(([x, y]) => Math.hypot(x, y));
  const out = r.findIndex((v) => v > 1.1);
  const seen = out < 0 ? o : o.slice(0, out);
  const last = o[n];
  return (
    <>
      <Choose names={KINDS.map(([k]) => k)} at={i} on={setI} label="The step" />
      <p>
        Here <i>s</i> = <i>x</i>² + <i>y</i>². Start at the distance <Scrub value={s} min={5} max={90} px={5} label="The first distance, in hundredths" show={(v) => dec(v / 100)} on={setS} /> and take <Scrub value={n} min={0} max={200} px={4} label="The number of steps" on={setN} /> steps.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The points of the orbit around the origin">
          <path className="axis" d="M20 230H440M230 20V440" />
          <circle className="rl-dash" cx={230} cy={230} r={2 * s} style={{ fill: "none" }} />
          {n <= 40 && <path className="rl-thin" d={"M" + seen.map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L")} />}
          {seen.map(([x, y], j) => (
            <circle key={j} className="rl-dot" cx={round(X(x))} cy={round(Y(y))} r={3.6} />
          ))}
          {out < 0 && <circle className="rl-dot--b" cx={round(X(last[0]))} cy={round(Y(last[1]))} r={7} />}
        </svg>
        <Said tall="13em">
          <p className="big">{out < 0 ? `The distance is now ${dec(r[n], 4)}.` : `Out of the picture after ${out} steps.`}</p>
          <p>{c === 0 ? "This step keeps every distance. It is stable, but nothing comes in." : c > 0 ? "In each step the distance is multiplied by 1 − s." : "In each step the distance is multiplied by 1 + s."}</p>
          <p>{c > 0 ? "Start at the distance 0.5. After how many steps is it at most 0.25 for the first time? And at most 0.125?" : c < 0 ? "Start nearer. Does it help?" : "Its derivative at the origin is the same as that of the two others."}</p>
        </Said>
      </div>
    </>
  );
}
