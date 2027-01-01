"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, combine, euclid } from "../ring-quotient/integers";
import { FEW, primesOf } from "./primes";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 6, b: 35 },
  { a: 10, b: 21 },
  { a: 4, b: 6 },
  { a: 1, b: 12 },
];

/** Two integers as generators of the integers: near each prime number, which of them is enough alone. */
export default function TwoNumbers() {
  const [{ a, b }, set] = useState(GIVEN[0]);
  const [g, u, v] = euclid(a, b);
  const bad = primesOf(g);
  return (
    <>
      <p>
        My two numbers are <Scrub value={a} min={0} max={40} label="The first number" on={(x) => set({ a: x, b })} /> and <Scrub value={b} min={0} max={40} label="The second number" on={(x) => set({ a, b: x })} />. Near each prime number: which of them generates alone?
      </p>
      <Choose names={GIVEN.map((x) => `${x.a} and ${x.b}`)} at={GIVEN.findIndex((x) => x.a === a && x.b === b)} on={(i) => set(GIVEN[i])} label="Two numbers to begin with" />
      <div className="places" style={{ "--n": 6, "--few": 3 } as React.CSSProperties}>
        {FEW.map((p) => {
          const good = [...new Set([a, b])].filter((x) => x % p);
          return (
            <span key={p} data-on={good.length ? "part" : "none"}>
              <span>
                <small>near {p}</small>
                {good.length ? good.join(", ") : "none"}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {g === 1
            ? a === 1 || b === 1
              ? "1 is among them, and it is enough everywhere."
              : `Together they generate all integers: ${combine(u, a, v, b)} = 1.`
            : g
              ? `They generate only the multiples of ${g}.`
              : "Two zeros generate only 0."}
        </p>
        <p>
          {g === 1
            ? a === 1 || b === 1
              ? "Here one and the same generator serves at every point."
              : "Near each prime number one of the two is enough. But neither is enough near all of them, so neither can be left out."
            : g
              ? `Near ${and(bad)} neither of the two generates, and together they do not either. One point is enough to see it.`
              : "So it is near every point."}
        </p>
      </div>
    </>
  );
}
