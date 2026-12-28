"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { gcd, least, power, units } from "./whole";

/** Fermat's test for the reader's number n and base a. */
export default function Fermat() {
  const [n, setN] = useState(91);
  const [a, setA] = useState(2);
  const [r, d, p] = [power(a, n - 1, n), gcd(a, n), least(n)];
  const pass = r === 1;
  const all = units(n).filter((b) => b > 1 && b < n - 1);
  const good = all.filter((b) => power(b, n - 1, n) === 1).length;
  return (
    <>
      <p>
        Test the number <Scrub value={n} min={7} max={1999} px={5} label="The number that is tested" on={setN} /> with the base <Scrub value={a} min={2} max={30} label="The base" on={setA} />.
      </p>
      <p className="big">
        {a}
        <sup>{n - 1}</sup> leaves the remainder {r} modulo {n}.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as CSSProperties}>
        <p>
          {pass
            ? `The number passes. That proves nothing yet.`
            : a % n === 0
              ? `Here ${n} divides the base, and the test says nothing.`
              : `So ${n} is certainly not a prime number${d > 1 ? `, and one could have seen it from the common divisor ${d} of the two` : ", and we have not seen a divisor"}.`}
        </p>
        <p>
          {p === n
            ? `It is a prime number, and so it passes with every base that it does not divide.`
            : `${n} = ${p} · ${n / p}. Of the ${all.length} bases from 2 to ${n - 2} that are coprime to it, ${good === 0 ? "none lets" : good === all.length ? "all let" : good === 1 ? "one lets" : `${good} let`} it pass${good === all.length ? ". No such base exposes it" : ""}.`}
        </p>
        <p className="hands__acts">
          {[91, 341, 561, 1729].map((v) => (
            <button key={v} type="button" className="btn" aria-pressed={v === n} onClick={() => setN(v)}>
              {v}
            </button>
          ))}
        </p>
      </div>
    </>
  );
}
