"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, about, graph } from "../prob-shared/parts";
import { gain, turn } from "./winds";
import "./flat-hills.css";

const FAR = 12;
const [LEFT, WIDE, TALL] = [20, 384, 300];
const X = (t: number) => LEFT + (t / FAR) * WIDE;

/** A gentle wind towards 0 for one, two or three numbers: what it saves, and where it loses. */
export default function OwnWind() {
  const [d, count] = useState<1 | 2 | 3>(2);
  const [a, setA] = useState(1);
  const [b, setB] = useState(2);
  const at = Array.from({ length: 97 }, (_, i) => gain(d, a, b, (i * FAR) / 96));
  const [top, low] = [Math.max(...at, 0), Math.max(...at.map((g) => -g), 0)];
  const scale = (TALL - 40) / Math.max(top + low, 0.2);
  const zero = 20 + Math.max(top, 0.2 - low) * scale;
  const Y = (g: number) => zero - g * scale;
  const curve = graph((t) => at[Math.round((t * 96) / FAR)], 0, FAR, X, Y, -Infinity, Infinity, 96);
  const from = turn(d, a, b);
  const edge = X(Math.min(from ?? FAR, FAR));
  return (
    <>
      <Choose names={["one number", "two numbers", "three numbers"]} at={d - 1} on={(i) => count((i + 1) as 1 | 2 | 3)} label="How many numbers are measured" />
      <p>
        The strength is <i>a</i> = <Scrub value={a} min={0.5} max={3} step={0.5} px={20} label="The strength a" show={(v) => dec(v, 1)} on={setA} />, and <i>b</i> = <Scrub value={b} min={1} max={9} px={16} label="The number b" on={setB} />.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 420 ${TALL + 34}`} className="art" role="img" aria-label="The gain at each distance of the truth from 0">
          <svg x={0} y={0} width={edge} height={TALL} viewBox={`0 0 ${edge} ${TALL}`}>
            <path className="hill-gain" d={`${curve}V${zero}H${LEFT}Z`} />
          </svg>
          <svg x={edge} y={0} width={420 - edge} height={TALL} viewBox={`${edge} 0 ${420 - edge} ${TALL}`}>
            <path className="hill-loss" d={`${curve}V${zero}H${LEFT}Z`} />
          </svg>
          <path className="hill-line" d={curve} />
          <path className="axis" d={`M${LEFT} ${zero}H${LEFT + WIDE}`} />
          {[0, 4, 8, 12].map((t) => (
            <text key={t} x={X(t)} y={TALL + 24} textAnchor="middle">
              {t}
            </text>
          ))}
        </svg>
        <Say tall={10.5} narrow={13}>
          <p className="big">{from === null ? "It gains for every truth." : from === 0 ? "It loses for every truth." : `It loses from the distance ${dec(from, 1)} on.`}</p>
          <p>
            At 0 it {at[0] >= 0 ? "saves" : "costs"} {about(Math.abs(at[0]))}, at the distance 6 it {at[48] >= 0 ? "saves" : "costs"} {about(Math.abs(at[48]), 4)}.
          </p>
          <p>
            {d < 3
              ? "A smaller a makes the loss smaller. It does not take it away."
              : a > 2
                ? "For three numbers a strength above 2 is too much. Try a smaller one."
                : "For three numbers no wind of this kind with a strength of at most 2 loses anywhere."}
          </p>
        </Say>
      </div>
      <p className="lab">To the right: how far the truth is from 0. Above the line the rule saves, below it loses. The height of the picture adapts itself.</p>
    </>
  );
}
