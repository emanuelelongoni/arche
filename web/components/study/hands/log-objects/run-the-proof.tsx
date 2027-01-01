"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { euclid, least, next } from "./primes";

const long = (n: number) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");

/** Euclid's proof as a program that the reader runs, beside one that promises more. */
export default function RunTheProof() {
  const [n, setN] = useState(7);
  const [k, pick] = useState(0);
  const big = euclid(n);
  const [e, q] = [least(big), next(n)];
  const p = k ? q : e;
  const r = Math.floor(Math.sqrt(p));
  const tries = Array.from({ length: Math.max(0, r - 1) }, (_, i) => i + 2);
  const between = Array.from({ length: q - n - 1 }, (_, i) => n + 1 + i);
  return (
    <>
      <p>
        Feed the proof with n = <Scrub value={n} min={1} max={18} px={18} label="The number n" on={setN} />. Which promise shall it keep?
      </p>
      <Choose names={["a larger prime", "the next prime"]} at={k} on={pick} label="The promise" />
      <div aria-live="polite" style={{ minHeight: "14.5em", marginTop: 14 }}>
        <p className="big">It returns {long(p)}.</p>
        <p>{k ? `It looks at one number after ${n} after the other, until one is prime. Euclid's proof tells it that this will end.` : `It calculates 1 · 2 ⋯ ${n} + 1 = ${long(big)}, and looks for the smallest divisor that is larger than 1.`}</p>
        <p>
          With it come the proofs: {long(p)} is larger than {n}. And it is prime, for {tries.length === 0 ? "it is larger than 1, and there is no number from 2 on whose square is at most this one" : tries.length < 4 ? `it leaves the ${tries.length > 1 ? "remainders" : "remainder"} ${tries.map((d) => p % d).join(", ")} on division by ${tries.join(", ")}` : `none of the numbers from 2 to ${long(r)} divides it`}
          {tries.length ? ", and a larger divisor would come with a smaller one" : ""}.{k && between.length ? ` ${between.length > 1 ? "Between them lie" : "Between them lies"} only ${between.join(", ")}, with the ${between.length > 1 ? "divisors" : "divisor"} ${between.map(least).join(", ")}.` : k ? " No number lies between them." : ""}
        </p>
        <p>{e === q ? "For this n both programs return the same." : k ? `The other program returns ${long(e)}. It has promised less.` : `The next prime would be ${q}. This was not promised.`}</p>
      </div>
    </>
  );
}
