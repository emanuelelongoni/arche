"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { MIRROR, quintic, SPLITS } from "./radical";
import "../fld-between/between.css";
import "./radical.css";

/** The curve y = x⁵ − 5x with the height −t, the roots of x⁵ − 5x + t in the plane, and what is known about a formula. */
export default function Neighbours() {
  const [t, set] = useState(-2);
  const z = quintic(t);
  const n = Math.abs(t);
  const split = (t < 0 ? MIRROR : SPLITS)[n];
  const real = n < 4 ? 3 : n === 4 ? 2 : 1;
  const X = (x: number) => 110 + 46 * x;
  const Y = (y: number) => 110 - 2.7 * y;
  const curve = Array.from({ length: 101 }, (_, i) => -2.3 + (4.6 * i) / 100).map((x) => `${X(x).toFixed(1)} ${Y(x ** 5 - 5 * x).toFixed(1)}`);
  return (
    <>
      <p className="rad-eq">
        <i>x</i>⁵ − 5<i>x</i> + <i>t</i> = 0 with <i>t</i> = <Scrub value={t} min={-30} max={30} label="The last number t" on={set} />
      </p>
      <div className="duo duo--even">
        <svg viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="img" aria-label={`The curve y = x⁵ − 5x and the height ${-t}`}>
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          <svg x={0} y={4} width={220} height={212} viewBox="0 4 220 212" className="btw__clip">
            <path d={`M${curve.join("L")}`} className="btw__curve" />
          </svg>
          <path d={`M4 ${Y(-t)}H216`} className="btw__level" />
          {z.filter((r) => !r[1]).map((r, k) => <circle key={k} cx={X(r[0])} cy={Y(-t)} r={5.5} className="btw__root" />)}
        </svg>
        <svg viewBox="0 0 220 220" className="art" style={{ maxWidth: 300 }} role="img" aria-label="The five roots in the plane of the complex numbers">
          <path d="M4 110H216M110 4V216" className="btw__axis" />
          {z.map((r, k) => <circle key={k} cx={110 + 46 * r[0]} cy={110 - 46 * r[1]} r={6} className={r[1] ? "btw__open" : "btw__root"} />)}
        </svg>
      </div>
      <div aria-live="polite">
        <p className="big">{real}{n === 4 ? " different" : ""} real root{real > 1 ? "s" : ""}. {split || n === 12 ? "There is a formula." : "There is no formula."}</p>
        <p>
          {split
            ? `The polynomial is a product of smaller ones over the rational numbers: ${split}.`
            : n === 12
              ? "The polynomial is irreducible over the rational numbers, and yet its real root is a sum of four fifth roots."
              : real === 3
                ? "The polynomial is irreducible over the rational numbers. Conjugation exchanges just two roots, so all 120 permutations are symmetries."
                : `The polynomial is irreducible over the rational numbers. Conjugation exchanges two pairs, so our proof is silent for t = ${signed(t)}. A computer finds that there is no formula.`}
        </p>
      </div>
    </>
  );
}
