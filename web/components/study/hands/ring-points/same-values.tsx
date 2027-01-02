"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, mod, upTo } from "../ring-quotient/integers";
import { primesIn } from "../ring-spec/spectrum";
import { alike } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [12, 30, 16, 36];

/** The elements of ℤ/n: press one, and see which others have the same value at every point. */
export default function SameValues() {
  const [{ n, x }, set] = useState({ n: 12, x: 5 });
  const at = primesIn(n);
  const same = alike(x, n);
  const more = same.length > 1;
  const root = at.reduce((a, p) => a * p, 1);
  return (
    <>
      <p>
        My ring is ℤ/<Scrub value={n} min={2} max={36} label="The modulus" on={(v) => set({ n: v, x: Math.min(x, v - 1) })} />. Press an element. It turns dark, and the light ones are the others that have the same value as it at every point:
      </p>
      <Choose names={GIVEN.map((g) => `ℤ/${g}`)} at={GIVEN.indexOf(n)} on={(i) => set({ n: GIVEN[i], x: Math.min(x, GIVEN[i] - 1) })} label="A ring to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(n).map((y) => (
          <button key={y} type="button" aria-pressed={y === x} data-on={y === x ? "full" : same.includes(y) ? "part" : undefined} onClick={() => set({ n, x: y })}>
            {y}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p>
          {at.length > 1 ? `There are ${at.length} points, one for each prime number that divides ${n}: the ideals (${at.join("), (")}) of all multiples. For a map to a field sends ${n} = 0 to 0, and so it sends one of the prime factors to 0.` : `There is one point, the ideal (${at[0]}) of all multiples of ${at[0]}.`} The value of {x} is {and(at.map((p) => `${mod(x, p)} at (${p})`))}.
        </p>
        <p className="big">{more ? `${same.length} elements have ${at.length > 1 ? "these values" : "this value"}.` : `Only ${x} has ${at.length > 1 ? "these values" : "this value"}.`}</p>
        <p>
          Two elements have the same value at (p) exactly when p divides their difference.{" "}
          {at.length > 1
            ? `If ${at.length > 2 ? "all" : "both"} of these different prime numbers divide the difference, so does their product. So all values agree exactly when the difference is a multiple of ${at.join(" · ")} = ${root}.`
            : `So here the values agree exactly when the difference is a multiple of ${root}.`}{" "}
          {more
            ? `ℤ/${n} has ${same.length} such multiples, and not all of them are 0.`
            : `The only such multiple in ℤ/${n} is 0, and so an element is known from its values.`}
        </p>
      </div>
    </>
  );
}
