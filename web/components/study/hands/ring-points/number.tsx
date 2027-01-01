"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, minus, mod } from "../ring-quotient/integers";
import { primesIn } from "../ring-spec/spectrum";
import { PLACES } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 60, b: 90 },
  { a: 60, b: -60 },
  { a: 17, b: 2 },
  { a: 5, b: 2315 },
];

/** Two integers as functions on the prime numbers: their values, where they are zero, and where they agree. */
export default function Integers() {
  const [{ a, b }, set] = useState(GIVEN[0]);
  const same = primesIn(Math.abs(a - b));
  const row = (x: number, name: string) => (
    <>
      <span className="places__name">{name}</span>
      {PLACES.map((p) => (
        <span key={p} data-on={mod(a, p) === mod(b, p) ? "part" : undefined}>
          {mod(x, p)}
        </span>
      ))}
    </>
  );
  return (
    <>
      <p>
        My two integers are <Scrub value={a} min={-200} max={2400} label="The first integer" on={(v) => set({ a: v, b })} /> and <Scrub value={b} min={-200} max={2400} label="The second integer" on={(v) => set({ a, b: v })} />. Their values at the first six prime numbers:
      </p>
      <Choose names={GIVEN.map((g) => `${minus(g.a)} and ${minus(g.b)}`)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => set(GIVEN[i])} label="Two integers to begin with" />
      <div className="places" style={{ "--n": PLACES.length + 1 } as React.CSSProperties}>
        <span className="places__name">at</span>
        {PLACES.map((p) => (
          <span key={p} className="places__name">
            {p}
          </span>
        ))}
        {row(a, minus(a))}
        {row(b, minus(b))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {a === b ? "It is twice the same integer." : same.length ? `They have the same value at ${and(same)}, and at no other prime number.` : "They have different values at every prime number."}
        </p>
        <p>
          {a === b
            ? "So the values agree at every prime number."
            : `The difference is ${minus(a - b)}. ${same.length ? "At exactly these prime numbers it is zero, and they need not all stand in the table. An integer other than 0 is zero at only finitely many prime numbers." : "It has no prime divisor, so it is zero nowhere."}`}
        </p>
      </div>
    </>
  );
}
