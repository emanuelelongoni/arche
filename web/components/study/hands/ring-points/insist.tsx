"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, upTo } from "../ring-quotient/integers";
import { primesIn } from "../ring-spec/spectrum";
import { insist } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 20, s: 2 },
  { n: 15, s: 6 },
  { n: 14, s: 5 },
  { n: 16, s: 6 },
];

/** A clock on which one hour is to have an inverse: what becomes zero, what is left, and where the inverse is. */
export default function Insist() {
  const [{ n, s }, set] = useState(GIVEN[0]);
  const { left, k, one } = insist(n, s);
  const gone = primesIn(n).filter((p) => s % p === 0);
  const stay = primesIn(n).filter((p) => s % p);
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={2} max={36} label="How many hours" on={(v) => set({ n: v, s: Math.min(s, v - 1) })} /> hours I insist on an inverse for <Scrub value={s} min={0} max={n - 1} label="The hour that gets an inverse" on={(v) => set({ n, s: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => `${g.s} on ${g.n} hours`)} at={GIVEN.findIndex((g) => g.n === n && g.s === s)} on={(i) => set(GIVEN[i])} label="A clock to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(n).map((x) => (
          <span key={x} data-on={x % left === 0 ? "none" : "part"}>
            <span>
              {x}
              <small>↦ {x % left}</small>
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {left === 1 ? "Everything becomes zero." : left === n ? `It costs nothing. 1/${s} is ${one}.` : `A clock with ${left} hours is left. There 1/${s} is ${one}.`}
        </p>
        <p>
          {left === n
            ? s === 1
              ? "1 had an inverse from the beginning."
              : `${s} · ${one} = ${s * one}, and this is 1 on the clock. The inverse was there from the beginning.`
            : left === 1
              ? s === 0
                ? "0 kills every hour."
                : k === 1
                  ? `${s} kills every hour.`
                  : `${Array(k).fill(s).join(" · ")} is 0 on the clock, so this denominator kills every hour.`
              : `${Array(k).fill(s).join(" · ")} · ${left} is 0 on the clock. So ${left} becomes zero, with all its multiples. Nothing else does, for on the clock with ${left} hours ${s} has an inverse already.`}
        </p>
        <p>
          Look at the prime divisors of {n}. {gone.length ? `${s} is a multiple of ${and(gone)}, so ${gone.length > 1 ? "these primes go" : "this prime goes"}. ` : ""}
          {stay.length ? `${gone.length ? "What stays is" : "All stay:"} ${and(stay)}, with the full power that divides ${n}. A map to a field is still possible if one of the primes that stay is 0 in the field.` : "None stays, and no map to a field is possible any more."}
        </p>
      </div>
    </>
  );
}
