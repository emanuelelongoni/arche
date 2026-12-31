"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { POLYNOMIALS, repeated } from "./layers";
import { Poly } from "./poly";
import "./layers.css";

const PRIMES = [0, 2, 3, 5];
const NUMBER = ["", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve"];
const TIMES = (e: number) => (e === 1 ? "once" : e === 2 ? "twice" : `${NUMBER[e]} times`);

/** The same irreducible polynomial in several characteristics: how many roots, and how often each. */
export default function Roots() {
  const [k, setK] = useState(5);
  const [i, setI] = useState(1);
  const f = POLYNOMIALS[k];
  const p = PRIMES[i];
  const e = repeated(f, p);
  const n = f[0].x;
  const m = n / e;
  const R = m === 1 ? 0 : 62;
  return (
    <>
      <Choose names={POLYNOMIALS.map((g, j) => <Poly key={j} f={g} />)} at={k} on={setK} label="The polynomial" />
      <Choose names={PRIMES.map((q) => (q ? `modulo ${q}` : "rational"))} at={i} on={setI} label="The coefficients" />
      <div className="duo">
        <svg viewBox="0 0 260 200" className="art" role="img" aria-label={`${m} different roots, each ${TIMES(e)}`}>
          {R > 0 && <circle cx={130} cy={100} r={R} className="lay__ring" />}
          {Array.from({ length: m }, (_, j) => {
            const w = (2 * Math.PI * j) / m - Math.PI / 2;
            return Array.from({ length: e }, (_, r) => <circle key={`${j} ${r}`} cx={(130 + R * Math.cos(w)).toFixed(1)} cy={(100 + R * Math.sin(w)).toFixed(1)} r={5 + 3.6 * r} className={r ? "lay__halo" : "lay__dot"} />);
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {n} = {m} · {e}
          </p>
          <p>
            {m === 1 ? "One root" : `${NUMBER[m][0].toUpperCase()}${NUMBER[m].slice(1)} different roots`}, {m === 1 ? "" : "each "}
            {TIMES(e)}.
          </p>
          <p>
            {e > 1
              ? `${e} is the largest power of ${p} that divides all exponents.`
              : p
                ? `Not all exponents are divisible by ${p}. So the derivative is not 0.`
                : "With rational coefficients the derivative of a polynomial that is not constant is never 0."}
          </p>
        </div>
      </div>
    </>
  );
}
