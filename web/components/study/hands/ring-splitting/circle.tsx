"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod } from "../ring-quotient/integers";
import { run } from "./idempotents";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 28, a: 2 },
  { n: 27, a: 6 },
  { n: 25, a: 7 },
  { n: 20, a: 15 },
];

/** The powers of a modulo n: the way in, the circle, and the idempotent on it. */
export default function Circle() {
  const [{ n, a }, set] = useState(GIVEN[0]);
  const { list, from, long, at } = run(a, n);
  // The exponent of the idempotent is never larger than the number of different powers.
  const e = list[at - 1];
  return (
    <>
      <p>
        The powers of <Scrub value={a} min={0} max={n - 1} label="The element" on={(v) => set({ n, a: v })} /> modulo <Scrub value={n} min={2} max={30} label="The modulus" on={(v) => set({ n: v, a: Math.min(a, v - 1) })} />, until one comes back:
      </p>
      <Choose names={GIVEN.map((g) => `${g.a} modulo ${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => set(GIVEN[i])} label="An element to begin with" />
      <div className="places" style={{ "--n": 10, "--few": 6 } as React.CSSProperties}>
        {list.map((v, i) => (
          <span key={i} data-on={i + 1 === at ? "full" : i + 1 >= from ? "part" : undefined}>
            <span>
              <small>
                <i>a</i>
                <sup>{i + 1}</sup>
              </small>
              {v}
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          The next power is <i>a</i>
          <sup>{list.length + 1}</sup> = {list[from - 1]}, and this is <i>a</i>
          <sup>{from}</sup> again.{" "}
          {long === 1 ? "From there on nothing changes." : `So ${long} powers form the circle, in the light colour.`} The first multiple of {long} from {from} on is {at}.
        </p>
        <p className="big">
          <i>a</i>
          <sup>{at}</sup> = {e} is idempotent: {e} · {e} {e * e < n ? "=" : `= ${e * e}, which is`} {e}
          {e * e < n ? "" : ` modulo ${n}`}.
        </p>
        <p>
          {e === 0
            ? `So ${a} is nilpotent.`
            : e === 1
              ? at === 1
                ? "So 1 is a unit, its own inverse."
                : `So ${a} is a unit, and its inverse is ${list[at - 2]}, the power just before.`
              : `So ${a} is neither a unit nor nilpotent, and ℤ/${n} splits, with ${e} and ${mod(1 - e, n)}.`}
        </p>
      </div>
    </>
  );
}
