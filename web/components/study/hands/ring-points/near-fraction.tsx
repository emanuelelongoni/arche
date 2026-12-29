"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, minus } from "../ring-quotient/integers";
import { atPrime, order } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 18, b: 5 },
  { a: 7, b: 12 },
  { a: 50, b: 27 },
  { a: 0, b: 1 },
];
const POINTS = [2, 3, 5, 7];
const over = (a: number, b: number) => (b === 1 ? minus(a) : `${minus(a)}/${b}`);

/** One fraction seen near several prime numbers: how often it is zero there, and what is left, which has an inverse. */
export default function NearFraction() {
  const [{ a, b }, set] = useState(GIVEN[0]);
  const [at, look] = useState(1);
  const p = POINTS[at];
  const k = a ? order(a, p) - order(b, p) : 0;
  const strip = (x: number) => (x ? x / p ** order(x, p) : 0);
  const g = gcd(strip(a), strip(b));
  const v = a ? over(strip(a) / g, strip(b) / g) : "0";
  const value = atPrime(a, b, p);
  const ring = (
    <>
      ℤ<sub>({p})</sub>
    </>
  );
  return (
    <>
      <p>
        My number is <Scrub value={a} min={-100} max={100} label="The numerator" on={(v) => set({ a: v, b })} /> / <Scrub value={b} min={1} max={60} label="The denominator" on={(v) => set({ a, b: v })} />. Or begin with
      </p>
      <Choose names={GIVEN.map((q) => over(q.a, q.b))} at={GIVEN.findIndex((q) => q.a === a && q.b === b)} on={(i) => set(GIVEN[i])} label="A number to begin with" />
      <Choose names={POINTS.map((q) => `near ${q}`)} at={at} on={look} label="Near which prime number" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          {!a ? (
            "0 is 0 near every point."
          ) : (
            <>
              {over(a / gcd(a, b), b / gcd(a, b))} = {p}
              <sup>{minus(k)}</sup> · {a < 0 ? `(${v})` : v}
            </>
          )}
        </p>
        <p>
          {!a ? (
            `0 = ${p}ᵏ · 0 for every k ≥ 0. So 0 is a multiple of every power of ${p}, and no k belongs to it.`
          ) : k < 0 ? (
            <>
              This equation holds in ℚ. In lowest terms {p} divides the denominator. So the number does not lie in the ring {ring}, and it has no value at {p}.
            </>
          ) : k > 0 ? (
            <>
              It lies in the ring {ring} and is zero at {p}, {k === 1 ? "once" : k === 2 ? "twice" : `${k} times`}: it is a multiple of {p}<sup>{k}</sup> in the ring, and not of {p}<sup>{k + 1}</sup>. It has no inverse there. What is left, {v}, has one.
            </>
          ) : (
            <>
              It lies in the ring {ring}, and its value at {p} is {value}, not 0. So it has an inverse there, {over(Math.sign(a) * (b / gcd(a, b)), Math.abs(a) / gcd(a, b))}.
            </>
          )}
        </p>
      </div>
    </>
  );
}
