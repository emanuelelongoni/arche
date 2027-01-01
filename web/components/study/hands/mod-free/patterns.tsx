"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../ring-quotient/integers";
import { patterns } from "./free";
import "../ring-quotient/cells.css";

const GIVEN: { name: string; rows: number[][] }[] = [
  { name: "two triples", rows: [[1, 2, 3], [4, 5, 6]] },
  { name: "both even", rows: [[2, 4, 0], [6, 2, 8]] },
  { name: "three triples", rows: [[1, 2, 3], [4, 5, 6], [7, 8, 8]] },
  { name: "three, and not enough", rows: [[1, 2, 3], [4, 5, 6], [7, 8, 9]] },
];
const word = (k: number) => [4, 2, 1].map((b) => (k & b ? "odd" : "even"));

/** Some triples of integers, seen only as even and odd: which of the eight patterns their combinations show. */
export default function Patterns() {
  const [rows, set] = useState(GIVEN[0].rows);
  const seen = patterns(rows);
  const no = upTo(8).find((k) => !seen.includes(k));
  return (
    <>
      <p>My triples. Pull the numbers, or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify(g.rows) === JSON.stringify(rows))} on={(i) => set(GIVEN[i].rows)} label="Triples to begin with" />
      {rows.map((r, i) => (
        <p key={i}>
          ({r.map((x, j) => [j ? ", " : "", <Scrub key={j} value={x} min={-9} max={9} label={`Triple ${i + 1}, entry ${j + 1}`} on={(v) => set(rows.map((q, k) => (k === i ? q.map((y, l) => (l === j ? v : y)) : q)))} />])})
        </p>
      ))}
      <div className="places" style={{ "--n": 4, "--few": 2 } as React.CSSProperties}>
        {upTo(8).map((k) => (
          <span key={k} data-on={seen.includes(k) ? "part" : "none"}>
            {word(k).join(" ")}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{seen.length === 8 ? "All 8 patterns occur." : `Only ${seen.length} of the 8 patterns occur${seen.length === 1 ? "s" : ""}.`}</p>
        <p>
          {no === undefined
            ? "So with one eye closed nothing stands in the way. Whether the triples generate all triples of integers is not decided by this. For (1, 2, 3), (4, 5, 6), (7, 8, 8) all patterns occur, but the sum of the first two entries is always a multiple of 3, so (1, 0, 0) is no combination. For (1, 0, 0), (0, 1, 0), (0, 0, 1) all patterns occur too, and these generate everything."
            : `No combination has the pattern ${word(no).join(", ")}. So a triple like (${[4, 2, 1].map((b) => (no & b ? 1 : 0)).join(", ")}) is not a combination, and these triples do not generate everything.`}
        </p>
        {rows.length === 2 && <p>Whatever the two triples are, there are never more than 4.</p>}
      </div>
    </>
  );
}
