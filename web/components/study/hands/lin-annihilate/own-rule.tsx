"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { roots } from "../lin-shared/poly";
import { Combination, Ratio } from "../lin-shared/parts";
import { reduced } from "./rules";
import "../lin-shared/parts.css";

const T = <i>T</i>;
const GIVEN = [
  { name: "T + 1", r: [1, 1] },
  { name: "−1", r: [0, -1] },
  { name: "3T − 2", r: [3, -2] },
  { name: "T", r: [1, 0] },
];

/** An equation T² = aT + b of the reader's own, and what it tells: the inverse, the possible eigenvalues and all powers. */
export default function OwnRule() {
  const [[a, b], set] = useState<number[]>([2, 1]);
  const [n, to] = useState(5);
  const [p, r] = reduced(a, b, n);
  const { exact, text } = roots(a, -b);
  return (
    <>
      <p>
        <span className="big">
          <i>T</i>
          <sup>2</sup> = <Scrub value={a} min={-4} max={4} px={20} label="The number before T" on={(v) => set([v, b])} /> <i>T</i> + <Scrub value={b} min={-4} max={4} px={20} label="The number alone" on={(v) => set([a, v])} />
        </span>
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === `${a},${b}`)} on={(i) => set(GIVEN[i].r)} label="An equation to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p className="big">{b ? "It can be undone." : "The equation gives no way back."}</p>
        <p>
          {b ? (
            <>
              <Combination of={[{ c: q(b), v: "1" }]} /> = {a ? <>{T}({T} {a < 0 ? "+" : "−"} {Math.abs(a)})</> : <>{T} · {T}</>}. So the inverse is <Combination of={[{ c: q(1, b), v: T }, { c: q(-a, b) }]} />.
            </>
          ) : a ? (
            <>
              It says {T}({T} {a < 0 ? "+" : "−"} {Math.abs(a)}) = 0. If {T} can be undone, then {T} = {signed(a)}, and nothing else.
            </>
          ) : (
            <>It says {T} twice is 0. On a space other than 0 such an operator can never be undone.</>
          )}
        </p>
        <p>
          {exact ? (
            exact.length === 2 ? (
              <>
                Only <Ratio v={exact[0]} /> and <Ratio v={exact[1]} /> can be eigenvalues.
              </>
            ) : (
              <>
                Only <Ratio v={exact[0]} /> can be an eigenvalue.
              </>
            )
          ) : text ? (
            <>Only {text} can be eigenvalues.</>
          ) : (
            "No real number can be an eigenvalue."
          )}
        </p>
        <p>
          {T}
          <sup>
            <Scrub value={n} min={2} max={12} px={18} label="The power of T" on={to} />
          </sup>{" "}
          = <Combination of={[{ c: q(p), v: T }, { c: q(r) }]} />
        </p>
      </div>
    </>
  );
}
