"use client";

import { useState } from "react";
import { factors } from "./euclid";
import "./spaces.css";

const PRIMES = [2, 3, 5, 7, 11, 13, 17];
const list = (all: number[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** The reader says which primes shall be all. The progression around 1 names a number that needs another one. */
export default function AllPrimes() {
  const [chosen, choose] = useState([2, 3, 5]);
  const d = chosen.reduce((a, b) => a * b, 1);
  const f = factors(d + 1);
  const other = [...new Set(f)];
  return (
    <>
      <p>Suppose that these were all the primes. Press one to take it in or to leave it out.</p>
      <div className="cards" role="group" aria-label="All primes, supposedly">
        {PRIMES.map((p) => (
          <button key={p} type="button" aria-pressed={chosen.includes(p)} onClick={() => choose(PRIMES.filter((q) => (q === p) !== chosen.includes(q)))}>
            {p}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          {!chosen.length ? "P(1, 1) contains 2" : `P(1, ${d}) contains ${d + 1}`}
          {f.length === 1 ? ", and this is a prime." : ` = ${f.join(" · ")}.`}
        </p>
        <p>{!chosen.length ? "Without any prime nothing is taken away, and every integer is left. Already 2 needs a prime divisor." : `No number in this progression is a multiple of ${chosen.length === 1 ? chosen[0] : list(chosen).replace(/ and (\d+)$/, " or $1")}. Yet ${d + 1} has a prime divisor. So your list was not complete.`}</p>
        <p>
          {f.length === 1 ? `The prime ${f[0]} was missing.` : `The number ${d + 1} is not itself a prime, but ${other.length === 1 ? `the prime ${other[0]} was` : `the primes ${list(other)} were`} missing.`}
        </p>
      </div>
    </>
  );
}
