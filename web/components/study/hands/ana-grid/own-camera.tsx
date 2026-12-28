"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { slow } from "./waves";

const X = (x: number) => 20 + (x * 520) / (2 * Math.PI);
const wave = (j: number) => `M${Array.from({ length: 521 }, (_, i) => (i * 2 * Math.PI) / 520).map((x) => `${X(x).toFixed(1)} ${(110 - 85 * Math.sin(j * x)).toFixed(1)}`).join("L")}`;
const name = (j: number) => (
  <>
    {j < 0 && "−"}sin{Math.abs(j) === 1 ? " " : ` ${Math.abs(j)}`}
    <i>x</i>
  </>
);

/** The reader's own wave and grid: the slow wave for which it is taken. */
export default function OwnCamera() {
  const [i, setI] = useState(10);
  const [N, setN] = useState(9);
  const j = slow(i, N);
  const n = (N - 1) / 2;
  return (
    <>
      <p>
        The wave sin <Scrub value={i} min={1} max={30} px={12} label="Number of the wave" on={setI} />
        <i>x</i> is looked at in <Scrub value={N} min={3} max={21} step={2} px={16} label="Number of points" on={(v) => setN(2 * Math.floor(v / 2) + 1)} /> points.
      </p>
      <svg viewBox="0 0 560 220" className="art" role="img" aria-label="The wave, the points, and the slow wave through the points">
        <path className="axis" d="M10 110H550" />
        <path className="goal" d={wave(i)} style={{ opacity: i === j ? 0 : 0.45 }} />
        <path className="hop hop-b" d={j ? wave(j) : "M20 110H540"} style={{ strokeWidth: 2.6 }} />
        {Array.from({ length: N + 1 }, (_, l) => (
          <circle key={l} cx={X((2 * Math.PI * l) / N)} cy={110 - 85 * Math.sin((2 * Math.PI * ((i * l) % N)) / N)} r={6} className="dot-a" />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">{i === j ? "Seen as it is." : j === 0 ? "The grid sees nothing at all." : <>Taken for {name(j)}.</>}</p>
        <p>
          {i === j
            ? `With ${N} points the grid can tell apart all waves up to number ${n}, and this is one of them.`
            : j === 0
              ? `At each of the ${N} points this sine is 0, since ${i} is a multiple of ${N}.`
              : `${i} − ${signed(j) === String(j) ? j : `(${signed(j)})`} = ${i - j} is ${i - j === N ? "the number of points" : `${(i - j) / N} times ${N}`}. ${j < 0 ? "The minus sign is the wheel that turns backwards." : "The slow wave runs forwards, only slower."}`}
        </p>
      </div>
    </>
  );
}
