"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { orbit, run, toGate } from "./near";

const R = 165;
const at = (x: number, r = R) => [round(230 + r * Math.sin(2 * Math.PI * x)), round(230 - r * Math.cos(2 * Math.PI * x))];
const LAST = 60;

/** Runners on a round track that all come to the gate, and a start that the reader chooses. */
export default function Track() {
  const [s, setS] = useState(10);
  const [n, setN] = useState(0);
  const o = orbit(run, s / 1000, LAST);
  const far = Math.max(...o.map(toGate));
  const x = o[n];
  // Before the first step from which on the runner is within one hundredth of the gate.
  let home = LAST;
  while (home > 0 && (o[home - 1] <= 0.01 || o[home - 1] >= 0.99)) home--;
  return (
    <>
      <p>
        The gate is at the top, and the runners go round clockwise. Start at <Scrub value={s} min={1} max={999} px={2} label="The start as a part of the track" show={(v) => dec(v / 1000, 3)} on={(v) => (setS(v), setN(0))} /> of the track.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The runner is at about ${dec(x, 3)} of the round track`}>
          <circle className="rl-pale" cx={230} cy={230} r={R} style={{ fill: "none" }} />
          <path className="rl-dash" d={`M${at(0, R - 22)}L${at(0, R + 22)}`} />
          <text x={230} y={230 - R - 32} textAnchor="middle">the gate</text>
          {o.slice(0, n).map((v, i) => (
            <circle key={i} className="rl-dot" cx={at(v)[0]} cy={at(v)[1]} r={4} />
          ))}
          <circle className="rl-dot--b" cx={at(x)[0]} cy={at(x)[1]} r={10} />
        </svg>
        <Said tall="15em">
          <p className="big">
            After {n === 1 ? "1 step" : `${n} steps`}: about {dec(x, 3)}
          </p>
          <p>
            On the whole way the runner gets as far as about {dec(far, 3)} of the track from the gate{home === 0 ? ", and is at most one hundredth away from the beginning." : `, and is at most one hundredth away for good after ${home === 1 ? "1 step" : `${home} steps`}.`}
          </p>
          <p>Can a runner who starts after the gate, between 0 and 0.01, stay within one hundredth of it all the way?</p>
          <p className="hands__acts">
            <Act on={() => setN(n + 1)} off={n >= LAST}>
              Take a step
            </Act>
            <Act on={() => setN(Math.min(LAST, n + 5))} off={n >= LAST}>
              Take five
            </Act>
            {n > 0 && <Act on={() => setN(0)}>Begin again</Act>}
          </p>
        </Said>
      </div>
    </>
  );
}
