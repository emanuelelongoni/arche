"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { GROUPS, PERMUTATIONS, shadow } from "./ask";
import "./ask.css";

const ROWS = [...new Set(PERMUTATIONS.map((s) => shadow(s).join()))];
const TONE = ["", "ask__a", "ask__b", "ask__c"];

/** All 24 permutations of four points, in six boxes according to what they do to the three pairings. */
export default function Colours() {
  const [i, setI] = useState(1);
  const { has } = GROUPS[i];
  const inside = PERMUTATIONS.filter(has);
  const boxes = ROWS.filter((r) => inside.some((s) => shadow(s).join() === r)).length;
  return (
    <>
      <Choose names={GROUPS.map((g) => g.name)} at={i} on={setI} label="The group" />
      <div className="ask__grid">
        {ROWS.map((r) => (
          <div key={r} className="ask__row">
            <svg viewBox="0 0 120 26" role="img" aria-label={`The pairings go to the places ${r}`}>
              {r.split(",").map((c, k) => <circle key={k} cx={34 + 26 * k} cy={13} r={8} className={TONE[+c]} />)}
            </svg>
            {PERMUTATIONS.filter((s) => shadow(s).join() === r).map((s) => <span key={s.join("")} data-on={has(s) || undefined}>{s.map((a) => a + 1).join("")}</span>)}
          </div>
        ))}
      </div>
      <div aria-live="polite">
        <p className="big">{boxes} {boxes === 1 ? "box" : "boxes"} with {inside.length / boxes} in each: {inside.length} permutations.</p>
        <p>
          If this is the group of an irreducible quartic over ℚ, {boxes === 6 ? "its cubic has no rational root, and the group of the cubic consists of all six permutations." : boxes === 3 ? "its cubic has no rational root, and the group of the cubic consists of the identity and the two cycles." : boxes === 1 ? "all three roots of its cubic are rational." : "exactly one root of its cubic is rational. This does not tell the square from the quarter turns."}
        </p>
      </div>
    </>
  );
}
