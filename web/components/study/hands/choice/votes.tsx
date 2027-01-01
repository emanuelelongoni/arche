"use client";

import { useState } from "react";
import { Ballot, NAMES } from "./ballot";
import { counts, ladder, rule, turn } from "./voting";

/** Four things, a vote of each pair, and the rule that names one of the four. */
export default function VotesOfFour() {
  const [votes, set] = useState(() => ladder(4));
  const c = counts(votes);
  const { most, taken } = rule(votes);
  const names = most.map((i) => NAMES[i]);
  return (
    <div className="duo">
      <Ballot votes={votes} on={(a, b) => set(turn(votes, a, b))} mark={(i) => (i === taken ? "taken" : undefined)} show={(i) => String(c[i])} />
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">The rule takes {NAMES[taken]}.</p>
        <p>
          The votes are {c.join(" + ")} = 6.{" "}
          {most.length === 1
            ? `${names[0]} alone has the most.`
            : most.length === 2
              ? `${names.join(" and ")} have the most, and from this pair ${NAMES[taken]} is taken.${Math.min(...c) ? " More evenly six votes cannot fall." : ""}`
              : `${names[0]}, ${names[1]} and ${names[2]} have the most. ${NAMES[taken]} is left over.`}
        </p>
      </div>
    </div>
  );
}
