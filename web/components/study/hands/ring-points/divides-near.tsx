"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and } from "../ring-quotient/integers";
import { primesIn } from "../ring-spec/spectrum";
import { dividesNear, doesWork, PLACES } from "./points";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 4, b: 6 },
  { a: 6, b: 12 },
  { a: 9, b: 10 },
  { a: 12, b: 18 },
];

/** Two positive integers near each prime number: one always divides the other, but not always the same one. */
export default function DividesNear() {
  const [{ a, b }, set] = useState(GIVEN[0]);
  const [r, t] = [doesWork(a, b), doesWork(b, a)];
  const [no, on] = [primesIn(r), primesIn(t)];
  return (
    <>
      <p>
        My two numbers are <i>a</i> = <Scrub value={a} min={1} max={60} label="The number a" on={(v) => set({ a: v, b })} /> and <i>b</i> = <Scrub value={b} min={1} max={60} label="The number b" on={(v) => set({ a, b: v })} />. Near each prime number, which divides the other? Here are the first six. The sentences below speak of all prime numbers.
      </p>
      <Choose names={GIVEN.map((g) => `${g.a} and ${g.b}`)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => set(GIVEN[i])} label="Two numbers to begin with" />
      <div className="places" style={{ "--n": 6, "--few": 3 } as React.CSSProperties}>
        {PLACES.map((p) => {
          const [x, y] = [dividesNear(a, b, p), dividesNear(b, a, p)];
          return (
            <span key={p} data-on={x && y ? undefined : x ? "part" : "full"}>
              <span>
                <small>near {p}</small>
                {x && y ? "both" : x ? `${a} | ${b}` : `${b} | ${a}`}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>
          The <i>r</i> for which <i>rb</i> is a multiple of <i>a</i> are {r === 1 ? "all integers, also 1." : `the multiples of ${r}. Near ${and(no)} none of them may be a denominator, and a does not divide b. Near all other primes ${r} may be one, and a divides b.`}
        </p>
        <p>
          The <i>r</i> for which <i>ra</i> is a multiple of <i>b</i> are {t === 1 ? "all integers, also 1." : `the multiples of ${t}. Near ${and(on)} none of them may be a denominator, and b does not divide a. Near all other primes ${t} may be one, and b divides a.`}
        </p>
        <p className="big">
          {r === 1 && t === 1
            ? "The two are equal."
            : r === 1
              ? `${a} divides ${b} near every prime number, and so it does among the integers.`
              : t === 1
                ? `${b} divides ${a} near every prime number, and so it does among the integers.`
                : "Near every prime number one divides the other, and yet neither does among the integers."}
        </p>
      </div>
    </>
  );
}
