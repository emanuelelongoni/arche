"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { mod, q } from "../lin-shared/exact";
import { OwnTable } from "../lin-shared/parts";
import { Exact } from "../lin-shared/written";
import { mirrored } from "./plane";
import "./invariant.css";

const FIELDS = [0, 3, 2];

/** A table of the reader's own as the sum of one that the mirror keeps and one whose sign it changes, or the reason why it is none. */
export default function OwnMirror() {
  const [m, set] = useState([[1, 5], [3, 2]]);
  const [p, over] = useState(0);
  const [[a, b], [c, d]] = m;
  const both = mirrored(b, c, p);
  const pick = (i: number) => {
    const n = FIELDS[i];
    over(n);
    if (n) set(m.map((r) => r.map((v) => mod(v, n))));
  };
  const minus = (n: [number, number]) => (p ? q(mod(-n[0], p)) : q(-n[0], n[1]));
  return (
    <>
      <p>Pull at the entries. Which numbers do you use?</p>
      <Choose names={["fractions", "remainders by 3", "remainders by 2"]} at={FIELDS.indexOf(p)} on={pick} label="The numbers" />
      <div className="named__row">
        <OwnTable of={m} on={set} min={p ? 0 : -9} max={p ? p - 1 : 9} />
        {both ? (
          <>
            <span>=</span>
            <Exact of={[[q(a), q(...both[0])], [q(...both[0]), q(d)]]} />
            <span>+</span>
            <Exact of={[[q(0), q(...both[1])], [minus(both[1]), q(0)]]} />
          </>
        ) : (
          <span>is no such sum.</span>
        )}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5em" } as React.CSSProperties}>
        {p === 2 ? (
          <>
            <p className="big">{both ? "The mirror already keeps it." : "Here the mirror takes nothing apart."}</p>
            <p>Since −1 = 1, a table whose sign changes is one that stays. Both kinds have equal entries beside the diagonal, and so have their sums. {both ? "Make the two entries different." : "In your table these entries are different."}</p>
          </>
        ) : (
          <>
            <p className="big">{b === c ? "The mirror already keeps it." : !a && !d && mod(b + c, p || Infinity) === 0 ? "The mirror only changes its sign." : "The mirror keeps the first part and changes the sign of the second."}</p>
            <p>{p ? "Dividing by 2 means multiplying by 2 here, since 2 · 2 = 1. So it works as before." : "The two entries beside the diagonal are half the sum and half the difference of yours."}</p>
          </>
        )}
      </div>
    </>
  );
}
