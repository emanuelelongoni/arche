"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { minus, mod } from "../ring-quotient/integers";
import { PRIMES, nearest, settled } from "./remainders";
import "../ring-quotient/cells.css";

const GIVEN = [
  { name: "1, and then only 0", r: PRIMES.map((_, k) => (k ? 0 : 1)) },
  { name: "always the last one", r: PRIMES.map((p) => p - 1) },
  { name: "those of 40", r: PRIMES.map((p) => mod(40, p)) },
  { name: "0, 1, 2, 3, 4, 5", r: PRIMES.map((_, k) => k) },
];
const HOW = ["2", "2 and 3", "2, 3, 5", "2 to 7", "2 to 11", "2 to 13"];

/** A list of remainders modulo the first primes, and for each step the integer nearest to 0 that is right so far. */
export default function EveryPrime() {
  const [r, set] = useState(GIVEN[0].r);
  const x = nearest(r);
  const from = settled(x);
  const calm = from < 4;
  return (
    <>
      <p>Pull at the remainders that you want. In each column stands the integer nearest to 0 that has all the remainders so far.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === r.join())} on={(i) => set(GIVEN[i].r)} label="A list to begin with" />
      <div className="places" style={{ "--n": 6 } as React.CSSProperties}>
        {PRIMES.map((p) => (
          <span key={p} className="places__name">
            by {p}
          </span>
        ))}
        {PRIMES.map((p, k) => (
          <span key={p}>
            <Scrub value={r[k]} min={0} max={p - 1} label={`The remainder by ${p}`} on={(v) => set(r.map((o, j) => (j === k ? v : o)))} />
          </span>
        ))}
        {x.map((v, k) => (
          <span key={k} aria-label={`Right for ${HOW[k]}: ${minus(v)}`} data-on={calm && k >= from ? "full" : "part"}>
            {minus(v)}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{calm ? `From the prime ${PRIMES[from]} on it is always ${minus(x[5])}.` : `The number has to change up to the prime ${PRIMES[from]}.`}</p>
        <p>
          {calm
            ? `So far this is the list of the integer ${minus(x[5])}. If the remainders go on like those of ${minus(x[5])}, it stays. One other remainder at a later prime, and it is lost.`
            : `${minus(x[5])} is right for these six primes. If the list belonged to an integer, the number would stop changing at some prime. Six primes cannot tell whether it will.`}
        </p>
      </div>
    </>
  );
}
