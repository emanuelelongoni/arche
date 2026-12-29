"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { B, LAKES, M, area, elbow, roll } from "./fields";

const STEPS = 60;

/** A pin on two arms is led round a lake, and a wheel adds up the sideways way of the second arm. */
export default function Planimeter() {
  const [k, setK] = useState(0);
  const [i, setI] = useState(6);
  const { shore } = LAKES[k];
  const inner = k === 2;
  const [S, ox, oy] = inner ? [68, 235, 235] : [88, 60, 380];
  const X = (x: number) => ox + S * x;
  const Y = (y: number) => oy - S * y;
  const p = shore(i / STEPS);
  const e = elbow(p);
  const u = [(p[0] - e[0]) / B, (p[1] - e[1]) / B];
  const w = [e[0] + M * u[0], e[1] + M * u[1]];
  const r = roll(shore, i / STEPS);
  const line = (n: number) => Array.from({ length: n + 1 }, (_, j) => shore((j * i) / STEPS / Math.max(1, n))).map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L");
  const lake = Array.from({ length: 120 }, (_, j) => shore(j / 120)).map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L");
  const done = i === STEPS;
  return (
    <>
      <Choose
        names={LAKES.map((l) => l.name)}
        at={k}
        on={(j) => {
          setK(j);
          setI(6);
        }}
        label="The lake"
      />
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label="A planimeter with its pin on the shore of a lake">
          <path className="rl-wash" d={`M${lake}Z`} />
          <path className="rl-thin" fill="none" d={`M${lake}Z`} />
          <path className="rl-b" fill="none" d={`M${line(90)}`} />
          <path className="rl-a" d={`M${round(X(0))} ${round(Y(0))}L${round(X(e[0]))} ${round(Y(e[1]))}L${round(X(p[0]))} ${round(Y(p[1]))}`} />
          <path className="rl-a" style={{ strokeWidth: 5 }} d={`M${round(X(w[0] - 0.13 * u[1]))} ${round(Y(w[1] + 0.13 * u[0]))}L${round(X(w[0] + 0.13 * u[1]))} ${round(Y(w[1] - 0.13 * u[0]))}`} />
          <circle className="rl-dot" cx={X(0)} cy={Y(0)} r={6} />
          <circle className="rl-open" cx={round(X(e[0]))} cy={round(Y(e[1]))} r={5} />
          <circle className="rl-dot rl-dot--b" cx={round(X(p[0]))} cy={round(Y(p[1]))} r={6} />
        </svg>
        <Said tall="14em">
          <p>
            The pin has gone <Scrub value={i} min={0} max={STEPS} label="How far the pin has gone" show={(v) => `${Math.round((100 * v) / STEPS)}`} on={setI} /> percent of the shore.
          </p>
          <p className="big">
            The roll times the length of the arm is {(B * r).toFixed(3)}.
          </p>
          <p>{!done ? "The lake is not closed yet." : inner ? `The area of the lake is ${area(shore).toFixed(3)}. Here the pole is inside, and something is missing.` : `The area of the lake is ${area(shore).toFixed(3)}.`}</p>
          <p className="hands__acts">
            <Act on={() => setI(Math.min(STEPS, i + 6))} off={done}>
              Go on
            </Act>
            <Act on={() => setI(STEPS)} off={done}>
              Once round
            </Act>
          </p>
        </Said>
      </div>
      <p className="lab">The dark point is the fixed pole. The short thick line on the second arm is the wheel, seen from above. It rolls only when the arm moves sideways.</p>
    </>
  );
}
