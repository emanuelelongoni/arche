"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, divisors } from "../ring-quotient/integers";
import { caught, largest, primesIn } from "./spectrum";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 60, a: 2 },
  { n: 90, a: 3 },
  { n: 72, a: 5 },
  { n: 72, a: 12 },
];

/** The ideals of ℤ/n: which contain a power of a, and the largest of those that contain none. */
export default function Avoid() {
  const [{ n, a }, set] = useState(GIVEN[0]);
  const top = largest(n, a);
  const all = divisors(n);
  return (
    <>
      <p>
        My ring is ℤ/<Scrub value={n} min={2} max={90} label="The modulus" on={(v) => set({ n: v, a: Math.min(a, v - 1) })} />, and <i>a</i> is <Scrub value={a} min={0} max={n - 1} label="The element a" on={(v) => set({ n, a: v })} />. Here are all ideals (<i>d</i>). Each has caught a power of <i>a</i>, or none:
      </p>
      <Choose names={GIVEN.map((g) => `${g.a} in ℤ/${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => set(GIVEN[i])} label="An element to begin with" />
      <div className="places" style={{ "--n": 6, "--few": 4 } as React.CSSProperties}>
        {all.map((d) => {
          const k = caught(n, a, d);
          return (
            <span key={d} data-on={k !== null ? "none" : top.includes(d) ? "full" : "part"}>
              <span>
                ({d === n ? 0 : d})
                <small>
                  {k === null ? (
                    "none"
                  ) : k === 0 ? (
                    "1"
                  ) : (
                    <>
                      a{k > 1 && <sup>{k}</sup>}
                    </>
                  )}
                </small>
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {!top.length ? `Even (0) has caught a power: ${a ? `${a} is nilpotent` : "a is 0"}.` : top.length === 1 ? `Without a power of ${a}, the largest is (${top[0] === n ? 0 : top[0]}).` : `Without a power of ${a}, ${and(top.map((d) => `(${d === n ? 0 : d})`))} are as large as possible.`}
        </p>
        <p>
          {!top.length
            ? `So no ideal is left, and ${a} is zero at every point: at ${and(primesIn(n))}.`
            : `${top.length > 1 ? "None of them lies in a larger one without such a power, and all are prime." : "It is prime."} So ${top.length > 1 ? "these are points" : "this is a point"} at which ${a} is not zero.`}
        </p>
        {top.length > 0 && all.length > top.length + all.filter((d) => caught(n, a, d) !== null).length && <p>The light ones contain no power of {a} either, but they lie in a dark one.</p>}
      </div>
    </>
  );
}
