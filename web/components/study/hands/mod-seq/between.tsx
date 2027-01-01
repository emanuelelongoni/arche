"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../ring-quotient/integers";
import "../ring-quotient/cells.css";

const GIVEN = [
  [2, 3, 5, 7],
  [4, 1, 6, 2],
  [3, 3, 3, 3],
  [1, 1, 1, 1],
];

/** A sequence of five finite modules, given by the sizes of what passes from each to the next. */
export default function Between() {
  const [z, set] = useState(GIVEN[0]);
  const size = upTo(5).map((i) => (z[i - 1] ?? 1) * (z[i] ?? 1));
  const all = z.reduce((p, k) => p * k, 1);
  return (
    <>
      <p>
        Five finite modules in an exact sequence with zeros at both ends. From each to the next passes some part. The sizes of these parts are{" "}
        {z.map((k, i) => (
          <span key={i}>
            {i ? ", " : ""}
            <Scrub value={k} min={1} max={9} label={`What passes from place ${i + 1} to place ${i + 2}`} on={(v) => set(z.map((o, j) => (j === i ? v : o)))} />
          </span>
        ))}
        .
      </p>
      <Choose names={GIVEN.map((g) => g.join(", "))} at={GIVEN.findIndex((g) => g.join() === z.join())} on={(i) => set(GIVEN[i])} label="Sizes to begin with" />
      <div className="places" style={{ "--n": 5, "--few": 5 } as React.CSSProperties}>
        {size.map((s, i) => (
          <span key={i} data-on={i % 2 ? "full" : "part"}>
            <span>
              {s}
              <small>{i && i < 4 ? `${z[i - 1]} · ${z[i]}` : " "}</small>
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>Each module has as many elements as die in it, times as many as pass on.</p>
        <p className="big">
          {size[0]} · {size[2]} · {size[4]} = {all} = {size[1]} · {size[3]}
        </p>
        <p>Each part that passes is counted twice: once where it leaves and once where it arrives. One of the two places is odd and the other is even. So all four numbers occur on both sides.</p>
      </div>
    </>
  );
}
