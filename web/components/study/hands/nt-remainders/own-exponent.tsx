"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { fixed, prime } from "./classes";
import { list } from "./parts";

/** An exponent n of the reader's choice, the divisors of n - 1, and the largest modulus that gives every number back. */
export default function OwnExponent() {
  const [n, set] = useState(37);
  const { rows, product } = fixed(n);
  const primes = rows.filter((r) => r.prime).map((r) => r.d + 1);
  return (
    <>
      <p className="rm-eq">
        <i>a</i>
        <sup>
          <Scrub value={n} min={2} max={121} px={9} label="The exponent" on={set} />
        </sup>{" "}
        gives every number back
      </p>
      <div className="rm-row" style={{ "--n": Math.max(rows.length, 6), maxWidth: `${Math.max(rows.length, 6) * 4.2}em` } as CSSProperties}>
        {rows.map((r) => (
          <span key={r.d} className="rm-top">
            {r.d}
          </span>
        ))}
        {rows.length < 6 && <span style={{ gridColumn: `span ${6 - rows.length}` }} />}
        {rows.map((r) => (
          <span key={r.d} data-kind={r.prime ? "yes" : "no"}>
            {r.d + 1}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as CSSProperties}>
        <p>
          Above are the divisors of {n - 1}, below the numbers one larger. {primes.length === 1 ? "Only 2 is prime." : `The primes are ${list(primes)}.`}
        </p>
        <p className="big">
          {product === 2 ? "The largest modulus is 2." : `The largest modulus is ${primes.join(" · ")} = ${product}.`}
        </p>
        <p>
          {n % 2 === 0
            ? `The exponent is even, so ${n - 1} is odd and has only odd divisors. So p − 1 is odd, and p = 2.`
            : product % n === 0 && !prime(n)
              ? `Look: ${n} is not a prime, and it divides this number.`
              : product % n === 0
                ? `The exponent ${n} is a prime itself, and it is among the primes.`
                : `The exponent ${n} is not a prime, and it is not among the divisors of this number.`}
        </p>
      </div>
    </>
  );
}
