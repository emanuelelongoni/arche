"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd, upTo } from "./groups";
import { Arrow, Dial, hour } from "./parts";
import { and, count } from "./said";

/** The residues modulo n under multiplication. The reader chooses n and a residue, and sees whether its multiples reach 1. */
export default function Inverses() {
  const [{ n, a }, put] = useState({ n: 12, a: 5 });
  const names = upTo(n).map(String);
  const one = 1 % n;
  const units = upTo(n).filter((x) => gcd(x, n) === 1);
  const multiples = [...new Set(upTo(n).map((b) => (a * b) % n))].sort((x, y) => x - y);
  const b = upTo(n).findIndex((x) => (a * x) % n === one);
  const d = gcd(a, n);
  return (
    <>
      <p>
        The residues modulo <Scrub value={n} min={1} max={24} label="The modulus" on={(m) => put({ n: m, a: Math.min(a, m - 1) })} />. Touch one of them to ask for its inverse. Those that have one are dark.
      </p>
      <div className="duo">
        <Dial names={names} look={(i) => (gcd(i, n) === 1 ? "on" : undefined)} now={a} pick={(i) => put({ n, a: i })} label={`The residues modulo ${n}`}>
          {b >= 0 && b !== a && <Arrow from={hour(a, n)} to={hour(b, n)} head={false} look="on" />}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{b < 0 ? `${a} has no inverse.` : b === a ? `${a} is its own inverse.` : `${a} and ${b} are inverse to each other.`}</p>
          <p>
            {n === 1
              ? "Modulo 1 there is only one residue. It is 0 and 1 at the same time, and 0 · 0 = 1."
              : b >= 0
                ? `${a} · ${b} = ${a * b}${a * b === 1 ? "" : `, and this is 1 modulo ${n}`}.`
                : a === 0
                  ? "Every multiple of 0 is 0."
                  : `Its multiples are ${multiples.length > 1 ? "only " : ""}${and(multiples)}. All are divisible by ${d}, because ${d} divides both ${a} and ${n}. So 1 is not among them.`}
          </p>
          <p>
            {count(units.length, "residue")} modulo {n} {units.length === 1 ? "has" : "have"} an inverse{n > 2 && units.length === n - 1 ? ": all but 0. So the residues other than 0 form a group" : ""}.
          </p>
        </div>
      </div>
    </>
  );
}
