"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, gcd, minus, mod } from "../ring-quotient/integers";
import { primesIn } from "../ring-spec/spectrum";
import { atPrime, PLACES } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 1, b: 3 },
  { a: 5, b: 6 },
  { a: 14, b: 21 },
  { a: -1, b: 10 },
];

/** A fraction as a function on the prime numbers: its values, and the places where it has none. */
export default function Fraction() {
  const [{ a, b }, set] = useState(GIVEN[0]);
  const [at, look] = useState(3);
  const p = PLACES[at];
  const g = gcd(a, b);
  const [x, y] = [a / g, b / g];
  const v = atPrime(a, b, p);
  const holes = primesIn(y);
  const zeros = x ? primesIn(Math.abs(x)) : [];
  return (
    <>
      <p>
        My fraction is <Scrub value={a} min={-60} max={60} label="The numerator" on={(v) => set({ a: v, b })} /> / <Scrub value={b} min={1} max={60} label="The denominator" on={(v) => set({ a, b: v })} />. I write it in lowest terms, x/y. The fractions with powers of y as denominators form a ring. For a prime number p that does not divide y it has exactly one map to ℤ/p, and this gives the value at p. Press a prime number:
      </p>
      <Choose names={GIVEN.map((q) => `${minus(q.a)}/${q.b}`)} at={GIVEN.findIndex((q) => q.a === a && q.b === b)} on={(i) => set(GIVEN[i])} label="A fraction to begin with" />
      <div className="places" style={{ "--n": 6, "--few": 3 } as React.CSSProperties}>
        {PLACES.map((q, i) => {
          const w = atPrime(a, b, q);
          return (
            <button key={q} type="button" aria-pressed={i === at} data-now={i === at || undefined} data-on={w === null ? "none" : "part"} onClick={() => look(i)}>
              <span>
                <small>at {q}</small>
                {w ?? "none"}
              </span>
            </button>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{v === null ? `At ${p} there is no value.` : `At ${p} the value is ${v}.`}</p>
        <p>
          {g > 1 && `In lowest terms the fraction is ${minus(x)}${y > 1 ? `/${y}` : ""}. `}
          {v === null ? `${p} divides the denominator ${y}, and 0 has no inverse.` : y === 1 ? `It is the remainder of ${minus(x)} on division by ${p}.` : `For ${y} · ${v} = ${y * v}, and this leaves the remainder ${mod(x, p)} on division by ${p}, as ${minus(x)} does.`}
        </p>
        <p>
          {holes.length ? `It has a value everywhere except at ${and(holes)}` : "It has a value at every prime number"}
          {x === 0 ? ", and it is zero everywhere." : zeros.length ? `, and it is zero at ${and(zeros)} only.` : ", and it is zero nowhere."}
        </p>
      </div>
    </>
  );
}
