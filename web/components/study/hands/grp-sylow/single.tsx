"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { listed } from "../grp-shared/board";
import { gcd, phi, room } from "./numbers";
import { primesOf } from "./sylow";

const MOST = 300;
const only = (n: number) => gcd(n, phi(n)) === 1;
const next = (n: number, good: (n: number) => boolean) => {
  let m = n + 1;
  while (m <= MOST && !good(m)) m++;
  return m <= MOST ? m : n;
};

/** Whether there is only one group with n elements, and otherwise a second one. */
export default function Single() {
  const [n, put] = useState(21);
  const ps = primesOf(n);
  const { square, pair } = room(n);
  const f = phi(n);
  const three = next(n, (m) => only(m) && primesOf(m).length > 2);
  const two = next(n, (m) => only(m) && primesOf(m).length > 1);
  return (
    <>
      <p className="big">
        How many groups have <Scrub value={n} min={1} max={MOST} px={7} label="The number of elements" on={put} /> {n === 1 ? "element" : "elements"}?
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{square || pair ? "More than one." : "Only one."}</p>
        <p>
          {n === 1
            ? "Only the trivial one."
            : square
              ? `${square}² = ${square * square} divides ${n}. Beside the cyclic group there is ${n === square * square ? `C × C, with C cyclic of order ${square}` : `the product of two cyclic groups, with ${square} and ${n / square} elements`}.`
              : pair
                ? `${pair[0]} divides ${pair[1]} − 1. So there is the group of ${pair[0] * pair[1]} maps x ↦ cx + d modulo ${pair[1]}${pair[0] * pair[1] === n ? "" : `, and its product with a cyclic group of ${n / pair[0] / pair[1]} elements`}. It is not cyclic.`
                : ps.length === 1
                  ? `${n} is a prime.`
                  : `The prime factors are ${listed(ps)}. None of them divides another one less 1. So every group with ${n} elements is cyclic.`}
        </p>
        <p>
          In numbers: φ({n}) = {f}, and the greatest common divisor of {n} and {f} is {gcd(n, f)}.
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={two === n} onClick={() => put(two)}>
          The next one like 15
        </button>
        <button type="button" className="btn" disabled={three === n} onClick={() => put(three)}>
          The next with three primes
        </button>
      </p>
    </>
  );
}
