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
  return (
    <>
      <p>
        My ring is ℤ/<Scrub value={n} min={2} max={36} label="The modulus" on={(v) => set({ n: v, x: Math.min(x, v - 1) })} />. Press an element. The light ones have the same value as it at every point:
      </p>
      <Choose names={GIVEN.map((g) => `ℤ/${g}`)} at={GIVEN.indexOf(n)} on={(i) => set({ n: GIVEN[i], x: Math.min(x, GIVEN[i] - 1) })} label="A ring to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(n).map((y) => (
          <button key={y} type="button" aria-pressed={y === x} data-on={y === x ? "full" : same.includes(y) ? "part" : undefined} onClick={() => set({ n, x: y })}>
            {y}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          The points are the multiples of {and(at)}. {at.length > 1 ? `There ${x} has the values ${and(at.map((p) => mod(x, p)))}.` : `There ${x} has the value ${mod(x, at[0])}.`}
        </p>
        <p className="big">{more ? `${same.length} elements have ${at.length > 1 ? "these values" : "this value"}.` : `Only ${x} has ${at.length > 1 ? "these values" : "this value"}.`}</p>
        <p>
          {more
            ? `They differ by multiples of ${n / same.length}. In ℤ/${n} these are zero at every point, and not all of them are 0.`
            : `No prime number divides ${n} twice. So here an element is known from its values.`}
        </p>
      </div>
    </>
  );
}
