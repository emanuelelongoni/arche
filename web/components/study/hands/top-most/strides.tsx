"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { closes, steps } from "./crowd";

const [L, R, BASE] = [24, 936, 118];

/** All strides from 1 to a little more, the places they cover together after each number of steps, and a target to be pulled along the line. */
export default function Strides() {
  const [w, setW] = useState(12);
  const [share, setShare] = useState(0.62);
  const svg = useRef<SVGSVGElement>(null);
  const from = closes(w);
  const end = from * 1.6 + 2;
  const X = (t: number) => L + (t / end) * (R - L);
  const at = Math.round(share * end * 100) / 100;
  const n = steps(w, at);
  const far = Math.floor(at);
  const b = 1 + w / 100;
  const put = (s: number) => setShare(clamp(s, 0.01, 0.99));
  return (
    <>
      <p>
        A crowd walks from 0 with all strides from 1 to{" "}
        <Scrub value={w} min={1} max={60} px={10} label="The longest stride" show={(v) => dec(1 + v / 100)} on={setW} />. Above the line are the places that it covers after 1, 2, 3, … steps. A small tick marks where each piece begins. Pull the target.
      </p>
      <svg ref={svg} viewBox="0 0 960 190" className="art" role="group" aria-label={`The places covered by all strides from 1 to ${dec(b)} after each number of steps, and a target at ${dec(at)}`}>
        {Array.from({ length: Math.floor(end) }, (_, i) => i + 1).map((k) => (
          <g key={k} className={k === n ? "rl-dot--b" : "rl-dot"} opacity={k === n ? 1 : 0.55}>
            <rect x={round(X(k))} y={k % 2 ? 62 : 84} width={round(Math.max(0, Math.min(R, X(k * b)) - X(k)))} height={16} />
            <rect x={round(X(k) - 0.5)} y={k % 2 ? 57 : 79} width={1} height={4} />
          </g>
        ))}
        <path className="axis" d={`M${L} ${BASE}H${R}`} />
        <path className="rl-dash" d={`M${round(X(from))} 40V${BASE + 8}`} />
        <text x={round(X(from))} y={BASE + 32}>
          {from}
        </text>
        <text x={L} y={BASE + 32}>
          0
        </text>
        <path className="rl-b" d={`M${round(X(at))} 40V${BASE}`} />
        <Grip svg={svg} x={X(at)} y={BASE} now={at} min={Math.round(end) / 100} max={Math.round(99 * end) / 100} kind="b" label="The target" move={(x) => put((x - L) / (R - L))} nudge={(d) => put(share + d * 0.01)} />
      </svg>
      <Said tall="5.5em">
        <p className="big">{n ? `${n} ${n === 1 ? "step" : "steps"} with the stride ${n === 1 ? dec(at) : `${dec(at)}/${n} ${(Math.round(at * 100) * 100) % n ? "≈" : "="} ${dec(at / n, 4)}`} ${n === 1 ? "leads" : "lead"} to the target.` : far < 1 ? "Nobody has come so near to 0. Even the first step is longer." : `Nobody hits the target at ${dec(at)}. After ${far} ${far === 1 ? "step" : "steps"} the fastest are at ${dec(far * b)}, and after ${far + 1} the slowest are at ${far + 1}.`}</p>
        <p>
          From the place {from} on there is no gap any more{w >= 50 ? "" : ", however far you go"}. {at >= from && n ? "Every target there is hit by some stride of the crowd." : "Before it there are gaps between the pieces."}
        </p>
      </Said>
    </>
  );
}
