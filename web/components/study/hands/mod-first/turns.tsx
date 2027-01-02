"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, mod, upTo } from "../ring-quotient/integers";
import { turns } from "./acts";
import "../ring-quotient/cells.css";

const GIVEN = [13, 7, 25, 65];

/** Which multiplications on a clock are quarter turns, so that the Gaussian integers can act there with i as this turn. */
export default function Turns() {
  const [{ n, k }, set] = useState({ n: 13, k: 5 });
  const all = turns(n);
  const twice = mod(k * k, n);
  const good = all.includes(k);
  const go = (m: number) => set({ n: m, k: Math.min(k, m - 1) });
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={2} max={65} label="How many hours" on={go} /> hours let <i>i</i> multiply by <Scrub value={k} min={0} max={n - 1} label="By which number i multiplies" on={(v) => set({ n, k: v })} />. Where does the hour 1 go, step by step?
      </p>
      <Choose names={GIVEN.map((g) => `${g} hours`)} at={GIVEN.indexOf(n)} on={(i) => go(GIVEN[i])} label="A clock to begin with" />
      <div className="places" style={{ "--n": 5 } as React.CSSProperties}>
        {upTo(5).map((j) => {
          const v = upTo(j).reduce((p) => mod(p * k, n), 1);
          return (
            <span key={j} data-on={j === 2 ? (good ? "full" : "none") : "part"}>
              {v}
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{good ? "The Gaussian integers act in this way." : "In this way they cannot act."}</p>
        <p>
          {`After two steps 1 has become ${twice}. ${good ? `This is −1 on the clock, because ${n - 1} + 1 = ${n}.` : `But it should be −1, and that is the hour ${n - 1}.`}`}
        </p>
        <p>
          {all.length === 0
            ? "On this clock no multiplication does it. The Gaussian integers cannot act here at all."
            : all.length === 1
              ? `Only the multiplication by ${all[0]} does it here. So there is one way to act.`
              : `The multiplications that do it here are those by ${and(all)}. So there are ${all.length} ways to act.`}
        </p>
      </div>
    </>
  );
}
