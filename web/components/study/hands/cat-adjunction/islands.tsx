"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { listed, toggled } from "../set-maps/words";
import { SETS, twins, waysBack } from "./kept";
import "./islands.css";

const CHOICES = [
  { name: "one of each kind", kept: [0, 1, 3] },
  { name: "all six", kept: [0, 1, 2, 3, 4, 5] },
  { name: "without the empty one", kept: [1, 3] },
];

/** The reader keeps some of six sets, with all maps between them. Is what is left equivalent to the whole? */
export default function Islands() {
  const [kept, keep] = useState(CHOICES[2].kept);
  const ways = waysBack(kept);
  const lost = ways.flatMap((w, i) => (w ? [] : [SETS[i].name]));
  const same = twins(kept);
  const all = ways.reduce((a, b) => a * b, 1);
  // Without the empty set, and with one of two elements, no set has exactly one map to each.
  const start = kept.includes(0) || kept.every((k) => SETS[k].n < 2);
  return (
    <>
      <p>A small category: six sets, with all maps between them. Press a set to keep it or to leave it out. Between the sets that you keep, all maps are kept.</p>
      <Choose names={CHOICES.map((c) => c.name)} at={CHOICES.findIndex((c) => c.kept.join() === kept.join())} on={(i) => keep(CHOICES[i].kept)} label="A choice" />
      <div className="isles">
        {[0, 1, 2].map((n) => (
          <div key={n}>
            {SETS.map((s, i) => s.n === n && (
              <button key={i} type="button" aria-pressed={kept.includes(i)} onClick={() => keep(toggled(kept, i))}>
                {s.name}
              </button>
            ))}
          </div>
        ))}
      </div>
      <p className="lab">Sets on one island are isomorphic.</p>
      <div className="duo__say" style={{ "--say": "13em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{lost.length ? "Not equivalent to the whole." : same ? "Equivalent to the whole, but not as small as it could be." : "Equivalent to the whole, and a skeleton."}</p>
        <p>
          {lost.length
            ? `No arrow was lost between the sets that you kept, so the inclusion is still full and faithful. But ${listed(lost)} ${lost.length === 1 ? "is" : "are"} isomorphic to nothing that is left.${!start ? " Nor is there any longer a set with exactly one map to each set: such a set would have to be empty." : ""}`
            : `For the way back each of the six sets needs a partner among the kept ones and an isomorphism to it. Here one can choose in ${all === 1 ? "one way" : `${all} ways`}, and every choice will do.`}
        </p>
        {!lost.length && (
          <p>
            “Two different objects are isomorphic” is {same ? `true here: ${SETS[same[0]].name} and ${SETS[same[1]].name}` : "false here, and true for all six"}. “Exactly one arrow leads from some object to each object” is true here and there.
          </p>
        )}
        {lost.length > 0 && kept.length === 0 && <p>You have kept nothing at all: the empty category.</p>}
      </div>
    </>
  );
}
