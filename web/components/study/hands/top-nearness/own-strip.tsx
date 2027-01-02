"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { SIGHTS, broken, core } from "./strip";
import "./spaces.css";

const PIXELS = Array.from({ length: 12 }, (_, i) => i);
const list = (all: number[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** The reader marks a set of pixels and says what a pixel sees. Below stand the pixels around which the set lies, and those around which these lie. */
export default function OwnStrip() {
  const [set, put] = useState([1, 2, 3, 6, 7, 8, 9]);
  const [at, choose] = useState(0);
  const { from } = SIGHTS[at];
  const inner = core(set, from);
  const bad = broken(set, from);
  const outside = (n: number) => from(n).find((m) => !inner.includes(m));
  return (
    <>
      <p>Each pixel sees</p>
      <Choose names={SIGHTS.map((s) => s.name)} at={at} on={choose} label="What a pixel sees" />
      <p className="lab">The set N. Press a pixel to put it in or to take it out. The strip goes on, with nothing in N.</p>
      <div className="pixels" role="group" aria-label="The set N">
        {PIXELS.map((n) => (
          <button key={n} type="button" aria-pressed={set.includes(n)} onClick={() => put(set.includes(n) ? set.filter((m) => m !== n) : [...set, n].sort((a, b) => a - b))}>
            {n}
          </button>
        ))}
      </div>
      <p className="lab">The set U: the pixels around which N lies</p>
      <div className="pixels" role="img" aria-label={inner.length ? `N lies around ${list(inner)}` : "N lies around no pixel"}>
        {PIXELS.map((n) => (
          <i key={n} data-in={inner.includes(n) ? (bad.includes(n) ? "lost" : "in") : undefined} />
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        {!set.length ? (
          <>
            <p className="big">N is empty, and it is open.</p>
            <p>It has no pixel around which it would have to lie.</p>
          </>
        ) : !inner.length ? (
          <>
            <p className="big">N lies around no pixel at all.</p>
            <p>So U is empty. The fourth rule asks nothing of this set.</p>
          </>
        ) : bad.length ? (
          <>
            <p className="big">The fourth rule breaks at {list(bad)}.</p>
            <p>
              N lies around {bad[0]}. But {bad[0]} sees {outside(bad[0])}, and N does not lie around {outside(bad[0])}. So U, the only hope for an open set, is not open.
            </p>
          </>
        ) : (
          <>
            <p className="big">{inner.length === set.length ? "N lies around each of its pixels. It is open." : "The fourth rule holds for this N, and U is open."}</p>
            <p>{at === 2 ? "So it is for every N, with this way of seeing: whatever a pixel sees, sees nothing more." : `N lies around ${list(inner)}, and so does U.`}</p>
          </>
        )}
      </div>
    </>
  );
}
