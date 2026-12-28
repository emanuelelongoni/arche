"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { between, fiveAt, winding } from "./lens";
import "./lens.css";

const R = 105;
const way = (s: number, n = 360) => Array.from({ length: n }, (_, i) => between(s, i / n));
/** Rounded with a small push, so that server and browser do not differ where a value lies halfway. */
const at = (v: number) => Math.round(v * 10 + 1e-6) / 10;

/** (1 − s)z + s z⁶ on the disc: on the left its zeros, on the right the way that it makes from the rim. */
export default function Zeros() {
  const [k, set] = useState(30);
  const s = k / 100;
  const r = s ? fiveAt(s) : Infinity;
  const half = k === 50;
  const turns = half ? null : winding(way(s));
  const seen = r <= 1.45;
  return (
    <>
      <p className="hands__line">
        <label>
          <i>s</i> = {dec(s, 2)} <input type="range" className="zeros__time" min={0} max={100} value={k} onChange={(e) => set(Number(e.target.value))} aria-label="The number s" />
        </label>
      </p>
      <div className="duo">
        <svg viewBox="0 0 660 340" className="art" role="img" aria-label={`On the left the disc and the zeros, on the right the way of the image${half ? " through zero" : `, which goes round zero ${turns} times`}`}>
          <circle cx={165} cy={165} r={R} className="zeros__disc" />
          {[0, 1, 2, 3, 4].map((j) => {
            const a = ((2 * j + 1) * Math.PI) / 5;
            return (
              <g key={j}>
                <line x1={165} y1={165} x2={at(165 + 152 * Math.cos(a))} y2={at(165 - 152 * Math.sin(a))} className="zeros__ray" />
                {seen && <circle cx={at(165 + R * r * Math.cos(a))} cy={at(165 - R * r * Math.sin(a))} r={6.5} className="zeros__dot" />}
              </g>
            );
          })}
          <circle cx={165} cy={165} r={6.5} className="zeros__dot" />
          <polygon points={way(s).map(([x, y]) => `${at(495 + 130 * x)},${at(165 - 130 * y)}`).join(" ")} className="zeros__way" />
          <circle cx={495} cy={165} r={5} className="zeros__dot" />
          <text x={165} y={330} className="skin__name">
            the disc and the zeros
          </text>
          <text x={495} y={330} className="skin__name">
            where the rim goes
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
          <p className="big">{half ? "The way goes through 0." : turns === 1 ? "Once round 0." : `${turns} times round 0.`}</p>
          <p>{half ? "Five zeros lie on the rim, all at the same moment." : turns === 1 ? (seen ? "One zero in the disc. Five others wait outside." : "One zero in the disc.") : "Six zeros in the disc, the middle one and five on the rays."}</p>
        </div>
      </div>
    </>
  );
}
