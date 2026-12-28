"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, upTo } from "../ring-quotient/integers";
import { primesOf, worker } from "./primes";
import "../ring-quotient/cells.css";

const GIVEN = [
  { x: 10, k: 15 },
  { x: 36, k: 12 },
  { x: 7, k: 30 },
  { x: 6, k: 24 },
];
const PRIMES = [2, 3, 5, 7];

/** Which numbers r bring rx into the multiples of k, and near which prime numbers one of them is a denominator. */
export default function WhoWorks() {
  const [{ x, k }, set] = useState(GIVEN[0]);
  const [at, look] = useState(1);
  const p = PRIMES[at];
  const d = worker(x, k);
  const bad = primesOf(d);
  return (
    <>
      <p>
        <i>N</i> consists of the multiples of <Scrub value={k} min={1} max={30} label="N consists of the multiples of" on={(v) => set({ x, k: v })} />, and <i>x</i> is <Scrub value={x} min={0} max={60} label="The element x" on={(v) => set({ x: v, k })} />. Which <i>r</i> bring <i>rx</i> into <i>N</i>?
      </p>
      <Choose names={GIVEN.map((g) => `x = ${g.x}, multiples of ${g.k}`)} at={GIVEN.findIndex((g) => g.x === x && g.k === k)} on={(i) => set(GIVEN[i])} label="An example to begin with" />
      <Choose names={PRIMES.map((q) => `near ${q}`)} at={at} on={look} label="Near which prime number" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(36).map((i) => {
          const r = i + 1;
          return (
            <span key={r} data-on={r % d ? undefined : r % p ? "full" : "part"}>
              {r}
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          {d === 1 ? "Every r does the work" : `The multiples of ${d} do the work`}.{" "}
          {d % p ? `Near ${p} the dark ones may be denominators, for ${p} does not divide them. So there x lies in N.` : `Near ${p} none of them may be a denominator, for ${p} divides them all. So there x does not lie in N.`}
        </p>
        <p className="big">
          {d === 1 ? "1 does the work, so x lies in N." : `1 does not do the work. Only near ${and(bad)} can one see it.`}
        </p>
      </div>
    </>
  );
}
