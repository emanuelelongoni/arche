"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { decided, orbit, saddle } from "./near";

const X = (x: number) => 60 + 340 * x;
const Y = (y: number) => 230 - 170 * y;

/** From (1, y) the points come nearer and are thrown up or down. The reader looks for the start in between. */
export default function Saddle() {
  const [a, setA] = useState(-50);
  const [b, setB] = useState(0);
  const y = a / 100 + b / 10000;
  const all = orbit(saddle, [1, y], 40);
  const out = all.findIndex((p) => Math.abs(p[1]) > 1.25);
  const o = all.slice(0, out < 0 ? 14 : Math.max(1, out));
  const end = decided(y);
  return (
    <>
      <p>
        Start at (1, <Scrub value={a} min={-100} max={0} px={6} label="The second coordinate, in hundredths" show={(v) => dec(v / 100)} on={(v) => (setA(v), setB(0))} />), and change it a little by <Scrub value={b} min={-99} max={99} px={5} label="A small change, in ten thousandths" show={(v) => dec(v / 10000, 4)} on={setB} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The orbit of the start (1, ${dec(y, 4)})`}>
          <path className="axis" d={`M20 ${Y(0)}H440M${X(0)} 20V440`} />
          <text x={436} y={Y(0) - 8} textAnchor="end" fontStyle="italic">x</text>
          <text x={X(0) + 10} y={32} fontStyle="italic">y</text>
          <path className="rl-thin" d={"M" + o.map((p) => `${round(X(p[0]))} ${round(Y(p[1]))}`).join("L")} />
          {o.map((p, i) => (
            <circle key={i} className={i ? "rl-dot" : "rl-dot--b"} cx={round(X(p[0]))} cy={round(Y(p[1]))} r={i ? 4.5 : 7} />
          ))}
          {o.slice(0, 4).map((p, i) => (
            <text key={i} x={round(X(p[0])) + 10} y={round(Y(p[1])) + 20} fontSize={15}>{i}</text>
          ))}
        </svg>
        <Said tall="13em">
          <p className="big">{end ? `Thrown ${end.up ? "up" : "down"}.` : "Still undecided."}</p>
          <p>{end ? `After ${end.n === 1 ? "1 step" : `${end.n} steps`} this is certain, for the point has reached or crossed the border of the strip between −x² and 0. From y = 0 the next step leads above the strip, and from y = −x² below it.` : "No side is certain after sixty steps."} The start is (1, {dec(y, 4)}).</p>
          <p>{end && end.n < 5 ? "Look for a start with which the decision comes later." : "Each further step without a decision makes the interval of the possible starts eight times as short."}</p>
        </Said>
      </div>
    </>
  );
}
