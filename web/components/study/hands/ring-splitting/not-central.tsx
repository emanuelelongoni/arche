"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { plus, same, times, type Two } from "../ring-free/count";
import { Matrix } from "../ring-free/matrix";

const ONE: Two = [1, 0, 0, 1];
const GIVEN: { name: string; e: Two; r: Two }[] = [
  { name: "a new one", e: [2, -1, 2, -1], r: [0, 0, 1, 0] },
  { name: "P from the text", e: [1, 0, 0, 0], r: [3, 1, 2, 4] },
  { name: "P with a diagonal r", e: [1, 0, 0, 0], r: [2, 0, 0, 3] },
  { name: "the identity", e: ONE, r: [3, 1, 2, 4] },
  { name: "no idempotent", e: [1, 1, 0, 1], r: [0, 0, 1, 0] },
];
const UNITS: Two[] = [
  [1, 0, 0, 0],
  [0, 1, 0, 0],
  [0, 0, 1, 0],
  [0, 0, 0, 1],
];

/** An idempotent matrix e and any matrix r: the part of r on either side of e. */
export default function NotCentral() {
  const [{ e, r }, set] = useState<{ e: Two; r: Two }>(GIVEN[0]);
  const square = times(e, e);
  const ok = same(square, e);
  const [re, er] = [times(r, e), times(e, r)];
  const passes = same(re, er);
  const central = UNITS.every((u) => same(times(u, e), times(e, u)));
  return (
    <>
      <div className="matrices">
        <span>
          <i>e</i> = <Matrix of={e} name="e" on={(m) => set({ e: m, r })} />
        </span>
        <span>
          <i>r</i> = <Matrix of={r} name="r" on={(m) => set({ e, r: m })} />
        </span>
      </div>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.e, e) && same(g.r, r))} on={(i) => set(GIVEN[i])} label="Matrices to begin with" />
      <div className="matrices">
        <span>
          <i>e</i>² = <Matrix of={square} />
        </span>
        <span>
          <i>re</i> = <Matrix of={re} />
        </span>
        <span>
          <i>r</i>(1 − <i>e</i>) = <Matrix of={plus(r, re, -1)} />
        </span>
        <span>
          <i>er</i> = <Matrix of={er} />
        </span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {!ok ? "This e is not idempotent." : central ? "This e is idempotent, and it commutes with every matrix." : passes ? "This e is idempotent, and it commutes with this r." : "This e is idempotent, but it does not commute with r."}
        </p>
        <p>
          {!ok
            ? "So e(1 − e) is not 0, and it belongs to the products re as well as to the products r(1 − e). Not even the addition splits."
            : central
              ? `It splits the ring, but only into everything and nothing, for it is ${e[0] ? "1" : "0"}.`
              : passes
                ? "One r proves nothing. Try another one."
                : "As far as addition goes, r is the sum of its two parts. But er and re are different, so the parts do not respect products."}
        </p>
      </div>
    </>
  );
}
