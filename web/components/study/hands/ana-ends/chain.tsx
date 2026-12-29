"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { ZEROS, chain } from "./ends";

const NAMES = ["first", "second", "third", "fourth"];
const [TOP, LONG] = [28, 320];

/** The hanging chain in one of its tones, and a weight on a thread that swings as fast. */
export default function Chain() {
  const [n, setN] = useState(1);
  const [t, setT] = useState(0);
  const mu = ZEROS[n - 1];
  const now = Math.cos((t * Math.PI) / 12);
  const at = (a: number) => "M" + Array.from({ length: 81 }, (_, i) => i / 80).map((x) => `${round(150 + 62 * a * chain(mu * x))} ${round(TOP + LONG * (1 - x))}`).join("L");
  const thread = LONG / mu;
  const swing = 0.2 * now;
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 370" className="art" role="img" aria-label={`The chain in its ${NAMES[n - 1]} tone, and a thread of ${(1 / mu).toFixed(3)} of its length`}>
          <path className="axis" d={`M90 ${TOP}H380`} />
          <path className="rl-thin" d={`M150 ${TOP}V${TOP + LONG}`} />
          <path className="rl-dash" d={at(1)} />
          <path className="rl-dash" d={at(-1)} />
          <path className="rl-a" fill="none" style={{ strokeWidth: 3.5 }} d={at(now)} />
          {ZEROS.slice(0, n - 1).map((z) => (
            <circle key={z} className="rl-open" cx={150} cy={round(TOP + LONG * (1 - z / mu))} r={6} />
          ))}
          <path className="rl-b" fill="none" d={`M320 ${TOP}L${round(320 + thread * Math.sin(swing))} ${round(TOP + thread * Math.cos(swing))}`} />
          <circle className="rl-dot" cx={round(320 + thread * Math.sin(swing))} cy={round(TOP + thread * Math.cos(swing))} r={7} />
        </svg>
        <Said tall="13em">
          <p>
            This is tone <Scrub value={n} min={1} max={4} label="The tone" show={String} on={setN} />, at the time <Scrub value={t} min={0} max={24} label="The time" show={(v) => `${v}/24`} on={setT} /> of one swing.
          </p>
          <p className="big">The thread has {(1 / mu).toFixed(3)} of the length of the chain.</p>
          <p>{n === 1 ? "The chain has no still point below the hand." : `The still points are at ${ZEROS.slice(0, n - 1).map((z) => (z / mu).toFixed(3)).join(", ").replace(/, ([^,]*)$/, " and $1")} of the height.`}</p>
          <p>The threads up to this tone have the sum {ZEROS.slice(0, n).reduce((s, z) => s + 1 / z, 0).toFixed(3)}.</p>
        </Said>
      </div>
      <p className="lab">The swings are drawn much larger than they may be. The circles are the still points.</p>
    </>
  );
}
