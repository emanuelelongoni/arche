"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { SEQUENCES, remainder, stays } from "./settle";
import "./filters.css";

/** A sequence of integers, seen through its remainders on division by the reader's k. */
export default function OwnSettle() {
  const [which, pick] = useState(0);
  const [k, by] = useState(7);
  const s = SEQUENCES[which];
  const all = s.all(12);
  const from = stays(which, k);
  const shown = (n: bigint) => (n < 10000000n ? String(n) : `…${String(n).slice(-4)}`);
  return (
    <>
      <p>A sequence of integers:</p>
      <Choose names={SEQUENCES.map((q) => q.name)} at={which} on={pick} label="The sequence" />
      <p>
        Its remainders on division by <Scrub value={k} min={1} max={40} px={12} label="The number k" on={by} />:
      </p>
      <div className="settle" role="img" aria-label={all.map((a) => remainder(a, k)).join(", ")}>
        {all.map((a, i) => (
          <span key={i} data-stays={(from !== null && i + 1 >= from) || undefined}>
            {remainder(a, k)}
            <small>{shown(a)}</small>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{from === null ? `For k = ${k} the remainders never stop changing.` : from === 1 ? `All terms are ${k}-close to each other.` : `From the term number ${from} on, all terms are ${k}-close to each other.`}</p>
        <p>
          {s.settles
            ? s.limit === null
              ? "For every k there is such a place. So the sequence settles down. But no integer is its limit."
              : `For every k there is such a place. And here a limit exists: each term is one less than a factorial, ${k === 1 ? "so for every k" : `so for k = ${k} as for every k`} the terms are finally k-close to −1.`
            : from === null
              ? "One such k is enough: this sequence does not settle down."
              : "But for another k they do change for ever. So this sequence does not settle down. Look for such a k."}
        </p>
      </div>
    </>
  );
}
