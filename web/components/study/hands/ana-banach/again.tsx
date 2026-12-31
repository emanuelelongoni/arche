"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { sums } from "./near";

const X = (i: number) => 24 + 34 * i;

/** Solve 3x = 1 with a machine that gives a rough answer every time. */
export default function Again() {
  const [c, setC] = useState(25);
  const [n, setN] = useState(1);
  const x = sums(c / 100, n);
  const now = x[n];
  const factor = (100 - 3 * c) / 100;
  const missing = factor ** n;
  // the scale is chosen so that all points fit into the picture
  const scale = Math.min(300, 160 / Math.max(...x.map((v) => Math.abs(v - 1 / 3))));
  const Y = (v: number) => 170 - scale * (v - 1 / 3);
  const show = (v: number) => (Math.abs(v) >= 1000 ? "more than 1000 in size" : Math.abs(v) < 5e-6 && v !== 0 ? "less than 0.00001 in size" : dec(v, 5));
  return (
    <>
      <p>
        The machine answers with <Scrub value={c} min={0} max={80} px={7} label="The factor of the machine" show={(v) => dec(v / 100, 2)} on={setC} /> times what one asks. Number of questions: <Scrub value={n} min={0} max={12} px={18} label="The number of questions" on={setN} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 340" className="art art--square" role="img" aria-label={`After ${n} questions the sum is ${show(now)}.`}>
          <path className="rl-dash" d="M10 170H450" />
          <text className="rl-right" x="450" y="162">one third</text>
          <path className="rl-a" d={`M${x.map((v, i) => `${X(i)} ${round(Y(v))}`).join("L")}`} />
          {x.map((v, i) => (
            <circle key={i} className={i === n ? "rl-dot--b" : "rl-dot"} cx={X(i)} cy={round(Y(v))} r={i === n ? 7 : 4} />
          ))}
        </svg>
        <Said tall="13em">
          <p className="big">
            The sum is {show(now)}.
          </p>
          <p>Three times this, and {show(missing)} is still missing to 1. This is the next question.{scale < 300 && " The picture is made smaller, so that all points fit into it."}</p>
          <p>
            {c === 0 ? "This machine always answers 0, and nothing happens." : Math.abs(factor) < 1e-9 ? "" : `Each question multiplies what is missing by ${dec(factor, 2)}.`} {Math.abs(factor) >= 1 ? "Will the sum ever come near to one third?" : "Make the machine worse. How bad may it be?"}
          </p>
        </Said>
      </div>
    </>
  );
}
