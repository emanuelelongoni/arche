"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "../fld-between/between.css";

/** Each rung: what is adjoined, and how many different permutations of the roots come from symmetries over this base. */
const CASES = [
  { name: "x³ − 3x + 1", top: "The field of the roots has degree 3. It is real, and the tower leaves it at once.", rungs: [["ℚ", 3], ["ω", 3], ["∛ω", 1]], end: "The first step did nothing to the roots. The second one took away the two symmetries that are not the identity. All three roots are now in the field." },
  { name: "x⁴ − 2x² − 1", top: "Four roots: ±√(1 + √2) and ±√(1 − √2).", rungs: [["ℚ", 8], ["√2", 4], ["√(1 + √2)", 2], ["√(1 − √2)", 1]], end: "The last rung is the image of the one before. Without it two symmetries would be left, the identity and one more." },
  { name: "x⁵ − 2", top: "Five roots: ⁵√2 times the fifth roots of 1.", rungs: [["ℚ", 20], ["ζ", 5], ["⁵√2", 1]], end: "ζ is a fifth root of 1 other than 1. The first layer has four symmetries, ζ to ζ, ζ², ζ³, ζ⁴, and the second has five." },
  { name: "x³ + x² − 2x − 1", top: "The roots are 2cos(k · 360°/7) with k = 1, 2, 3.", rungs: [["ℚ", 3], ["ζ", 1]], end: "ζ is a seventh root of 1 other than 1. One root sign, and no cube root. The field step has six symmetries, ζ to ζᵏ with k = 1, …, 6. But k and −k do the same to the three roots, so only three different ones are seen there." },
  { name: "x⁵ − 5x + 1", top: "Five roots, and all 120 permutations of them are symmetries.", rungs: [["ℚ", 120], ["√−51", 60], ["any root sign", 60], ["another one", 60]], end: "And so on. √−51 is up to a rational factor the product of the differences of the roots, and it changes its sign under each odd permutation. After it, however many root signs come, the 60 even permutations stay." },
] as { name: string; top: string; rungs: [string, number][]; end: string }[];

/** Two ladders side by side: fields going up, groups going down. The reader adds one root sign after the other. */
export default function Ladders() {
  const [i, choose] = useState(0);
  const [n, climb] = useState(0);
  const { name, top, rungs, end } = CASES[i];
  const stuck = i === 4;
  const y = (k: number) => 206 - k * 54;
  const done = n === rungs.length - 1;
  return (
    <>
      <Choose names={CASES.map((c) => c.name)} at={i} on={(j) => (choose(j), climb(0))} label="The equation" />
      <p>{top}</p>
      <div className="duo">
        <svg viewBox="0 0 300 232" className="art" style={{ maxWidth: 380 }} role="img" aria-label={`Rung ${n + 1} of ${rungs.length}: ${rungs[n][0]} has been adjoined, ${rungs[n][1]} symmetries of the roots are left`}>
          <text x={84} y={16} className="btw__no">adjoined</text>
          <text x={226} y={16} className="btw__no">symmetries left</text>
          <path d={`M24 ${y(n)}V${y(0)}M144 ${y(n)}V${y(0)}M180 ${y(n)}V${y(0)}M272 ${y(n)}V${y(0)}`} className="btw__line" />
          {rungs.slice(n + 1).map((_, k) => (
            <path key={`next-${k}`} d={`M24 ${y(n + 1 + k)}H144M180 ${y(n + 1 + k)}H272`} className="btw__ghost" />
          ))}
          {rungs.slice(0, n + 1).map(([f, left], k) => (
            <g key={k}>
              <path d={`M24 ${y(k)}H144M180 ${y(k)}H272`} className="btw__curve" />
              <text x={84} y={y(k) - 9} className="btw__name">{f}</text>
              <text x={226} y={y(k) - 9} className="btw__name">{left}</text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p className="big">{rungs[n][1] === 1 ? "Only the identity is left. All roots are reached." : `${rungs[n][1]} symmetries of the roots of ${name} are left.`}</p>
          {n > 0 && <p>{rungs[n][1] === rungs[n - 1][1] ? "This step did not change the symmetries of the roots." : `This step divided the number of the symmetries of the roots by ${rungs[n - 1][1] / rungs[n][1]}. The quotient of the two groups is commutative.`}</p>}
          {done && <p>{end}</p>}
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" disabled={done} onClick={() => climb(n + 1)}>{stuck && n > 0 ? "Try another root sign" : "Adjoin the next root sign"}</button> <button type="button" disabled={!n} onClick={() => climb(n - 1)}>Take it back</button>
      </p>
    </>
  );
}
