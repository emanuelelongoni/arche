"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { river, riverPieces } from "./line";

const SPREAD = [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5];
const X = (x: number) => 20 + x * 520;
const Y = (v: number) => Math.round((250 - clamp(v, -20, 20) * 120) * 10) / 10;
const FINE = [...Array.from({ length: 180 }, (_, i) => i / 200), ...Array.from({ length: 201 }, (_, i) => 0.9 + i / 2000)];

/** The reader's own river: how much it spreads, and into how many pieces it is cut. */
export default function OwnCurrent() {
  const [i, setI] = useState(2);
  const [m, setM] = useState(8);
  const e = SPREAD[i];
  const v = riverPieces(e, m);
  const h = 1 / m;
  const zig = h > 2 * e + 1e-12;
  const wrong = Math.max(...v.map((y, j) => Math.abs(y - river(e, j / m))));
  const seen = zig && wrong > 0.02;
  return (
    <>
      <p>
        The spreading is <i>ε</i> = <Scrub value={i} min={0} max={SPREAD.length - 1} px={26} show={(k) => SPREAD[k]} label="The spreading" on={setI} />, and the river is cut into <Scrub value={m} min={2} max={60} px={9} label="Number of pieces" on={setM} /> equal pieces.
      </p>
      <div className="duo">
        <svg viewBox="0 0 560 300" className="art" role="img" aria-label="The true solution and the calculated polygon">
          <defs>
            <clipPath id="own-current-field">
              <rect x={0} y={0} width={560} height={300} />
            </clipPath>
          </defs>
          <path className="axis" d="M8 250H552" />
          <g clipPath="url(#own-current-field)">
            <path className="goal" d={`M${FINE.map((x) => `${X(x).toFixed(1)} ${Y(river(e, x))}`).join("L")}`} />
            <path className="hop hop-b" d={`M${v.map((y, j) => `${X(j / m).toFixed(1)} ${Y(y)}`).join("L")}`} style={{ strokeWidth: 2.4 }} />
            {v.map((y, j) => (
              <circle key={j} cx={X(j / m).toFixed(1)} cy={Y(y)} r={m > 30 ? 3 : 4.5} style={{ fill: "var(--other)" }} />
            ))}
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
          <p className="big">{seen ? "It zigzags." : zig ? "It zigzags so little that one hardly sees it." : "No zigzag."}</p>
          <p>
            A piece has the length {dec(h, 3)}, and 2<i>ε</i> is {2 * e}. {zig ? "The pieces are too long." : "The pieces are short enough."}
          </p>
          <p>
            At the corners the largest error is {dec(wrong, wrong < 0.01 ? 4 : 2)}.{" "}
            {seen ? (m % 2 ? "With an odd number of pieces the first corner is too low. Take one more, and look again." : "Most of it stands beside the layer on the right. Take one piece more or less, and see how the whole river changes.") : e >= 0.2 ? "So much spreading leaves no thin layer at all." : ""}
          </p>
        </div>
      </div>
    </>
  );
}
