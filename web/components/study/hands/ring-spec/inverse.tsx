"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, poly } from "../ring-quotient/integers";
import Raised from "../ring-quotient/raised";
import { primesIn, series } from "./spectrum";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 27, a: 3 },
  { n: 10, a: 2 },
  { n: 36, a: 6 },
  { n: 7, a: 3 },
];

/** The coefficients of the inverse of 1 + aX, one after the other, modulo n: they stop, or they never do. */
export default function Inverse() {
  const [{ n, a }, set] = useState(GIVEN[0]);
  const { list, stops } = series(a, n);
  const bad = primesIn(n).filter((p) => a % p);
  const shown = stops ? [...list, 0] : list.slice(0, 11);
  return (
    <>
      <p>
        I look for the inverse of 1 + <Scrub value={a} min={0} max={n - 1} label="The coefficient a" on={(v) => set({ n, a: v })} />
        <i>X</i> modulo <Scrub value={n} min={2} max={36} label="The modulus" on={(v) => set({ n: v, a: Math.min(a, v - 1) })} />. Its coefficients are forced, each from the one before:
      </p>
      <Choose names={GIVEN.map((g) => `1 + ${g.a}X modulo ${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => set(GIVEN[i])} label="A polynomial to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {shown.map((v, i) => (
          <span key={i} data-on={v ? "part" : "none"}>
            {v}
          </span>
        ))}
        {!stops && <span className="places__name">…</span>}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          <Raised>{stops ? `They stop. The inverse is ${poly(list)}.` : "They never stop. There is no inverse."}</Raised>
        </p>
        <p>
          {!a
            ? "1 is its own inverse."
            : stops
              ? `Every prime divisor of ${n} divides ${a}. So ${a} is zero at every point, and one of its powers is 0.`
              : `At ${and(bad)} the coefficient ${a} is not zero. ${bad.length > 1 ? "There" : `Modulo ${bad[0]}`} the polynomial has the degree 1, and a product with it has at least the degree 1, or it is 0. So it is never 1.`}
        </p>
      </div>
    </>
  );
}
