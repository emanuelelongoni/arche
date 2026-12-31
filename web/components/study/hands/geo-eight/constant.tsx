"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { GOOD, POINTS, mixture, side } from "./mixture";

const [X, Y] = [(s: number) => 40 + 100 * s, (v: number) => 200 - 0.24 * v];
/** The curve, cut off where it leaves the picture. */
const curve = (values: number[]) =>
  "M" + values.map((v, i) => `${X(POINTS[i]).toFixed(1)} ${Math.min(420, Math.max(-20, Y(v))).toFixed(1)}`).join("L");

/** The reader chooses the constant c, and sees both functions. */
export default function Constant() {
  const [c, set] = useState(2);
  const at = side(c);
  const good = at === "nowhere";
  return (
    <>
      <p>
        Take <i>c</i> = <Scrub value={good ? 3.65 : c} min={0} max={8} step={0.05} px={6} label="The constant c" show={() => (good ? "36/π²" : dec(c))} on={(v) => set(Number(v.toFixed(2)))} />
        {good && ` = ${dec(GOOD, 4)}…`}
      </p>
      <svg viewBox="0 0 960 400" className="art" role="img" aria-label="The two mixtures as functions of the square of the length">
        <path d="M30 200H945" className="axis" />
        <svg x={0} y={0} width={960} height={400} viewBox="0 0 960 400" overflow="hidden">
          <path d={curve(mixture(c, -1))} className="hop hop-a" style={{ strokeWidth: 3 }} />
          <path d={curve(mixture(c, 1))} className="hop hop-b" style={{ strokeWidth: 3 }} />
        </svg>
        {[2, 4, 6, 8].map((s) => (
          <g key={s}>
            <circle cx={X(s)} cy={200} r={5} className="dot-a" />
            <path d={`M${X(s)} 200V376`} className="guide" />
            <text x={X(s)} y={394}>
              {s}
            </text>
          </g>
        ))}
        <text x={40} y={394} data-start="">
          |x|² =
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{good ? "The transform is nowhere negative." : `The transform is negative just ${at} |x|² = 2.`}</p>
        <p>
          The green curve is <i>f</i>₊ − <i>c</i> <i>f</i>₋. It is never positive beyond 2, for every <i>c</i> ≥ 0. The other one is its transform <i>f</i>₊ + <i>c</i> <i>f</i>₋.{" "}
          {good ? "It touches the line at 2 and does not cross it." : `It crosses the line at 2. ${at === "above" ? "Make c larger." : "Make c smaller."}`}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(GOOD)}>
          Take 36/π²
        </button>
      </p>
    </>
  );
}
