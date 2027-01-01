"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { plus, same, times, type Two } from "./count";
import { Matrix } from "./matrix";

const GIVEN: { name: string; s: Two; c: Two }[] = [
  { name: "two that do not commute", s: [0, 1, 0, 0], c: [1, 0, 0, 0] },
  { name: "c twice the identity", s: [0, 1, 1, 0], c: [2, 0, 0, 2] },
  { name: "c one more than s", s: [1, 2, 0, 1], c: [2, 2, 0, 2] },
  { name: "a turn and a mirror", s: [0, -1, 1, 0], c: [1, 0, 0, -1] },
];

/** Two integer matrices of the reader: the square of the sum, and what the expanded polynomial X² + 2cX + c² becomes. */
export default function Pass() {
  const [{ s, c }, set] = useState<{ s: Two; c: Two }>(GIVEN[0]);
  const [sc, cs] = [times(s, c), times(c, s)];
  const [sum, put] = [times(plus(s, c), plus(s, c)), plus(plus(times(s, s), cs, 2), times(c, c))];
  const ok = same(sc, cs);
  return (
    <>
      <div className="matrices">
        <span>
          <i>s</i> = <Matrix of={s} name="s" on={(m) => set({ s: m, c })} />
        </span>
        <span>
          <i>c</i> = <Matrix of={c} name="c" on={(m) => set({ s, c: m })} />
        </span>
      </div>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.s, s) && same(g.c, c))} on={(i) => set(GIVEN[i])} label="Two matrices to begin with" />
      <div className="matrices">
        <span>
          (<i>s</i> + <i>c</i>)² = <Matrix of={sum} />
        </span>
        <span>
          <i>s</i>² + 2<i>cs</i> + <i>c</i>² = <Matrix of={put} />
        </span>
      </div>
      <div className="matrices">
        <span>
          <i>sc</i> = <Matrix of={sc} />
        </span>
        <span>
          <i>cs</i> = <Matrix of={cs} />
        </span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{ok ? "Here s and c commute, and the two results are the same." : "Here s and c do not commute, and the two results differ."}</p>
        <p>
          {ok
            ? "This c does no harm. But all 2 × 2 matrices with integer entries are coefficients here. If they are to stay as they are, s must commute with every one of them, and not only with this c."
            : "The first is the square of the sum. The second comes from putting s into X² + 2cX + c². The first minus the second is sc − cs. So if the coefficients are to stay as they are, this one c is enough to forbid this s."}
        </p>
      </div>
    </>
  );
}
