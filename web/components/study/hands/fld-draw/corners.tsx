"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { family, sum } from "./draw";
import "./draw.css";

const PRIMES = [5, 7, 13, 17];

/** Which corners belong together: the reader multiplies the numbers of the corners by one number again and again. */
export default function Corners() {
  const [i, setI] = useState(3);
  const [m, setM] = useState(2);
  const p = PRIMES[i];
  const black = family(p, m);
  const pairs = black.filter((k) => 2 * k < p);
  const parts = (p - 1) / black.length;
  const s = sum(p, black);
  const [c, r] = [180, 116];
  const at = (k: number, d = r) => [c + d * Math.cos((2 * Math.PI * k) / p), 146 - d * Math.sin((2 * Math.PI * k) / p)];
  return (
    <>
      <Choose names={PRIMES.map((q) => `${q} corners`)} at={i} on={(k) => (setI(k), setM(2))} label="The number of corners" />
      <p>
        Begin at corner 1 and multiply the number by <Scrub value={m} min={1} max={p - 1} label="The multiplier" on={setM} /> again and again. Mirror images come along.
      </p>
      <div className="duo">
        <svg viewBox="0 0 360 292" className="art" role="img" aria-label={`Marked are the corners ${black.join(", ")}`}>
          <path d={`M30 146H330`} className="axis" />
          <path d={`M${Array.from({ length: p }, (_, k) => at(k).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`} className="drw__thin" />
          {Array.from({ length: p }, (_, k) => {
            const [x, y] = at(k);
            const [a, b] = at(k, r + 19);
            return (
              <g key={k}>
                <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={6} className={black.includes(k) ? "drw__root" : "drw__open"} />
                <text x={a.toFixed(1)} y={(b + 5).toFixed(1)} className="drw__no">
                  {k}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {black.length} of {p - 1} corners belong together.
          </p>
          <p>
            Twice the first coordinates of {pairs.length > 1 ? "the corners" : "the corner"} {pairs.join(", ")}, added: {s.toFixed(4).replace("-", "−")}
          </p>
          <p>
            {parts === 1
              ? "Everything except corner 0 is together, and the sum is −1."
              : parts === 2
                ? "There are two such families, so this number satisfies a quadratic equation with whole coefficients."
                : `There are ${parts} such families, so this number has degree ${parts}.`}
          </p>
        </div>
      </div>
    </>
  );
}
