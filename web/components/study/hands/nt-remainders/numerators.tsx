"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { numerator } from "./classes";
import "./remainders.css";

const PRIMES = [3, 5, 7, 11, 13, 17, 19];
const short = (n: bigint) => {
  const t = n.toString();
  return t.length > 24 ? `${t.slice(0, 8)}…${t.slice(-6)}` : t;
};

/** The numerator of 1 + 1/2^k + … + 1/(p-1)^k, and the factors p in it. */
export default function Numerators() {
  const [i, setI] = useState(2);
  const [k, setK] = useState(5);
  const p = PRIMES[i];
  const { rest, count, whole } = numerator(p, k);
  const [exponent, sum] = [k % p === 0, (k + 1) % (p - 1) !== 0];
  return (
    <>
      <Choose names={PRIMES.map((q) => `${q}`)} at={i} on={setI} label="The prime" />
      <p className="rm-eq">
        <span>1 + </span>
        <span>
          1/2
          <sup>
            <Scrub value={k} min={1} max={27} label="The exponent" on={setK} />
          </sup>
        </span>
        {p > 3 && (
          <>
            <span> + … + </span>
            <span>
              1/{p - 1}
              <sup>{k}</sup>
            </span>
          </>
        )}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
        <p>
          The numerator is {short(whole)}
          {whole.toString().length > 24 && `, a number with ${whole.toString().length} digits`}.
        </p>
        <p className="big">
          {count === 0 ? `It is not divisible by ${p}.` : count === 1 ? `It has one factor ${p}.` : `It has ${count} factors ${p}.`}
          {count > 0 && rest === BigInt(1) && " Nothing else is left."}
        </p>
        <p>
          {k % 2 === 0
            ? count
              ? "For an even exponent the terms of j and p − j do not cancel. The theorem speaks only of odd exponents."
              : `Here ${p - 1} divides ${k}, so every term is 1 modulo ${p}, and the sum is −1 modulo ${p}.`
            : exponent && sum
              ? `The second factor could come from either side: ${p} divides ${k}, and ${p - 1} does not divide ${k + 1}.`
              : exponent
                ? `The exponent ${k} brings the second factor. The sum does not, because ${p - 1} divides ${k + 1}.`
                : sum
                  ? `The second factor comes from the sum, because ${p - 1} does not divide ${k + 1}.`
                  : `${p - 1} divides ${k + 1}, and ${p} does not divide ${k}. So there is no second factor.`}
        </p>
      </div>
    </>
  );
}
