"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, mod, upTo } from "../ring-quotient/integers";
import { corrected, primesIn } from "./spectrum";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 36, a: 3 },
  { n: 48, a: 33 },
  { n: 60, a: 6 },
  { n: 45, a: 7 },
];

/** An element of ℤ/n with the values 0 and 1 only, corrected by cutting a power of a + b in the middle. */
export default function Cut() {
  const [{ n, a }, set] = useState(GIVEN[0]);
  const { b, k, e } = corrected(a, n);
  const at = primesIn(n);
  const values = at.map((p) => mod(a, p));
  const other = at.filter((p) => a % p > 1);
  return (
    <>
      <p>
        My ring is ℤ/<Scrub value={n} min={2} max={60} label="The modulus" on={(v) => set({ n: v, a: Math.min(a, v - 1) })} />. Press an element <i>a</i>. The light ones have only the values 0 and 1:
      </p>
      <Choose names={GIVEN.map((g) => `${g.a} in ℤ/${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => set(GIVEN[i])} label="An element to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 8 } as React.CSSProperties}>
        {upTo(n).map((x) => (
          <button key={x} type="button" aria-pressed={x === a} data-now={x === e || undefined} data-on={x === a ? "full" : at.every((p) => x % p < 2) ? "part" : undefined} onClick={() => set({ n, a: x })}>
            {x}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>
          At {and(at)} the value{at.length > 1 ? "s are" : " is"} {and(values)}.{" "}
          {k === null
            ? `At ${and(other)} it is neither 0 nor 1. So the product of a and b = 1 − a is not zero there, and no power of it is 0.`
            : `With b = 1 − a = ${b}, the product ab is ${mod(a * b, n)}`}
          {k !== null && k > 1 && (
            <>
              , and (ab)<sup>{k}</sup> = 0
            </>
          )}
          {k !== null && "."}
        </p>
        <p className="big">
          {k === null ? "This element cannot be corrected." : k === 1 ? `${a} is equal to its square already.` : `The corrected element is ${e}, with the ring around it.`}
        </p>
        {k !== null && k > 1 && (
          <p>
            It is the first half of (a + b)<sup>{2 * k - 1}</sup>, the {k} terms with at least {k} factors a. It has the same values as {a}, and {e} · {e} = {e! * e!}
            {e! * e! < n ? "." : `, which is ${e} in ℤ/${n}.`}
          </p>
        )}
      </div>
    </>
  );
}
