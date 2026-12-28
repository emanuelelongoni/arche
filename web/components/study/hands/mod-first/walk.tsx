"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../ring-quotient/integers";
import { lap, period } from "./acts";
import "../ring-quotient/cells.css";

type One = { n: number; x: number };
const GIVEN: { name: string; w: [One, One] }[] = [
  { name: "10 on 12, 4 on 24", w: [{ n: 12, x: 10 }, { n: 24, x: 4 }] },
  { name: "3 on 12, 3 on 15", w: [{ n: 12, x: 3 }, { n: 15, x: 3 }] },
  { name: "1 on 7, 3 on 7", w: [{ n: 7, x: 1 }, { n: 7, x: 3 }] },
  { name: "0 on 9, 0 on 20", w: [{ n: 9, x: 0 }, { n: 20, x: 0 }] },
];

/** Two walks on two clocks: at each hour that is reached stands after how many steps one comes there first. Can the two be told apart? */
export default function Walk() {
  const [w, set] = useState(GIVEN[0].w);
  const [r, s] = w.map(({ n, x }) => period(x, n));
  const change = (i: number, v: One) => set(w.map((o, j) => (j === i ? { n: v.n, x: Math.min(v.x, v.n - 1) } : o)) as [One, One]);
  return (
    <>
      <p>Two walks, each on its own clock. The small number says after how many steps one is there for the first time.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify(g.w) === JSON.stringify(w))} on={(i) => set(GIVEN[i].w)} label="Two walks to begin with" />
      {w.map(({ n, x }, i) => {
        const way = lap(x, n);
        const name = ["first", "second"][i];
        return (
          <div key={i} style={{ marginBottom: 14 }}>
            <p>
              By <Scrub value={x} min={0} max={n - 1} label={`The step of the ${name} walk`} on={(v) => change(i, { n, x: v })} /> on <Scrub value={n} min={2} max={24} label={`The hours of the ${name} clock`} on={(v) => change(i, { n: v, x })} /> hours:
            </p>
            <div className="places" style={{ "--n": 12, "--few": 8 } as React.CSSProperties}>
              {upTo(n).map((h) => {
                const k = way.indexOf(h);
                return (
                  <span key={h} data-on={k < 0 ? undefined : "part"}>
                    <span>
                      {h}
                      {k >= 0 && <small>{k}</small>}
                    </span>
                  </span>
                );
              })}
            </div>
          </div>
        );
      })}
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{r === s ? "Nobody can tell these walks apart." : "These walks can be told apart."}</p>
        <p>
          {r === s
            ? r === 1
              ? "Both stand still. Every integer kills 0."
              : `In both the multiples of ${r} lead back to 0, and no other numbers do. So “after k steps” on the first clock fits “after k steps” on the second, and sums fit too.`
            : `In the first the multiples of ${r} lead back to 0, in the second the multiples of ${s}. After ${Math.min(r, s)} step${Math.min(r, s) > 1 ? "s" : ""} one is at 0 and the other is not.`}
        </p>
      </div>
    </>
  );
}
