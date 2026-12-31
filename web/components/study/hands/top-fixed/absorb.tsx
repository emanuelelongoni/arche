"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph } from "../ana-shared/plot";
import { dec } from "../numbers";

const X = (x: number) => 230 + 100 * x;
const Y = (y: number) => 230 - 100 * y;

/** Factors for which the right multiple 1/(m − 4) lies on the scale, and 4, for which there is none. */
const FACTORS = [2, 3, 3.2, 3.5, 4, 4.5, 4.8, 5, 6];

/** A parabola and its image under (2x, my + x²). If they agree, y + cx² is a coordinate in which the step is linear. */
export default function Absorb() {
  const [at, setAt] = useState(7);
  const [c, setC] = useState(0);
  const [M, C] = [FACTORS[at], c / 100];
  // (x, −Cx²) goes to (2x, (1 − MC)x²).
  const D = -(1 - M * C) / 4;
  const same = Math.abs(D - C) < 1e-9;
  const cut = (k: number) => Math.min(2.1, Math.sqrt(2.1 / Math.max(0.01, Math.abs(k))));
  return (
    <>
      <p>
        The step takes (<i>x</i>, <i>y</i>) to (2<i>x</i>, <Scrub value={at} min={0} max={FACTORS.length - 1} px={24} label="The second factor" show={(v) => dec(FACTORS[v], 1)} on={setAt} /><i>y</i> + <i>x</i>²). Try the coordinate <i>v</i> = <i>y</i> + <Scrub value={c} min={-200} max={200} px={3} label="The multiple of the square, in hundredths" show={(v) => dec(v / 100)} on={setC} /> <i>x</i>².
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={same ? "The curve and its image agree" : "The curve on which v is zero, and its image"}>
          <path className="axis" d="M20 230H440M230 20V440" />
          <path className="rl-b" d={graph((x) => -D * x * x, X, Y, -cut(D), cut(D), 80)} />
          <path className="rl-a" d={graph((x) => -C * x * x, X, Y, -cut(C), cut(C), 80)} strokeDasharray={same ? "10 8" : undefined} />
        </svg>
        <Said tall="14em">
          <p className="big">{same ? "The curve goes to itself." : "The curve goes to another curve."}</p>
          <p>
            Green is the curve on which <i>v</i> is 0, and the other colour shows where the step carries it. If the step is to multiply <i>v</i> by {dec(M, 1)} and do nothing else, 0 has to stay 0.
          </p>
          <p>
            One step makes of <i>v</i> the number {dec(M, 1)}<i>v</i>
            {same ? (
              ", and nothing else."
            ) : (
              <span style={{ whiteSpace: "nowrap" }}>
                {" "}
                {4 * C + 1 - M * C < 0 ? "−" : "+"} {dec(Math.abs(4 * C + 1 - M * C), 3)} <i>x</i>².
              </span>
            )}
          </p>
          <p>{M === 4 ? "With the factor 4 no multiple helps. The term keeps step." : same && Math.abs(C) === 2 ? "This multiple has the largest absolute value on the scale. Now take the factor 4 itself. Can any multiple work?" : same ? "Now move the factor nearer to 4. How large must the multiple be there?" : "Look for the multiple with which the two agree."}</p>
        </Said>
      </div>
    </>
  );
}
