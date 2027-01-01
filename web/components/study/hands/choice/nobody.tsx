"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Ballot, NAMES } from "./ballot";
import { fixed, ladder, symmetries, turn } from "./voting";

const SIZES = [3, 4, 5, 6];

/** A search for votes whose symmetries leave nobody in place. */
export default function Nobody() {
  const [votes, set] = useState(() => ladder(3));
  const stay = fixed(votes);
  const names = NAMES.filter((_, i) => stay[i]);
  const many = symmetries(votes).length;
  const n = votes.length;
  return (
    <>
      <div className="hands__acts">
        <Choose label="How many things" names={SIZES.map((s) => `${s} things`)} at={SIZES.indexOf(n)} on={(i) => set(ladder(SIZES[i]))} />
      </div>
      <div className="duo">
        <Ballot votes={votes} on={(a, b) => set(turn(votes, a, b))} mark={(i) => (stay[i] ? "taken" : "free")} show={() => ""} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{names.length ? (names.length === 1 ? `Only ${names[0]} is marked.` : names.length === n ? "All are marked." : `${names.slice(0, -1).join(", ")} and ${names.at(-1)} are marked.`) : "Nobody is marked."}</p>
          <p>
            {many === 1 ? "Only the renaming that changes nothing respects all votes. " : `There are ${many} renamings that respect all votes, with the one that changes nothing. `}
            {names.length === 0
              ? `So no fair rule can name anybody here, and there is no fair rule for ${n} things.`
              : many === 1
                ? "So in this vote each thing differs from all others, and can be named. Make the votes more alike."
                : `In this vote one can name ${names.length === 1 ? "the marked one" : "a marked one"}.${n === 4 ? " Can you lose every mark?" : ""}`}
          </p>
        </div>
      </div>
    </>
  );
}
