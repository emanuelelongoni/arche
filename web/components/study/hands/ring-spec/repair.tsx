"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { minus } from "../ring-quotient/integers";
import { fits, repair } from "./spectrum";
import "../ring-quotient/cells.css";

const RINGS = [6, 12, 36, 72];
const fr = (a: number | string, b: number | string) => (
  <span className="fr">
    <sup>{a}</sup>⁄<sub>{b}</sub>
  </span>
);

/** Two fractions a/2 and b/3 in ℤ/n that fit together: what the hasty combination gives, and what the repaired one gives. */
export default function Repair() {
  const [at, pick] = useState(1);
  const [a, setA] = useState(1);
  const [b, setB] = useState(1);
  const n = RINGS[at];
  const { m, hasty, g1, g2, b1, b2, c1, c2, s } = repair(n, a, b);
  const right = fits(hasty, a, 2, n) && fits(hasty, b, 3, n);
  return (
    <>
      <p>In which ring?</p>
      <Choose names={RINGS.map((r) => `ℤ/${r}`)} at={at} on={pick} label="Which ring" />
      <p>
        There I give <Scrub value={a} min={0} max={11} label="The numerator over 2" on={setA} /> / 2 on <i>D</i>(2) and <Scrub value={b} min={0} max={11} label="The numerator over 3" on={setB} /> / 3 on <i>D</i>(3).
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
        <p>
          The hasty recipe, with 1 = −2 + 3: the numerators give {b} − {a} = {minus(b - a)}{hasty === b - a ? "" : `, that is ${hasty}`}. {right ? "It is right" : "It is wrong"}
          {m ? (right ? ", by luck: " : ": ") : ". For "}
          {`${a} · 3 − ${b} · 2 = ${minus(3 * a - 2 * b)}, and this is ${m ? "not " : ""}0 in ℤ/${n}.`}
        </p>
        {m ? (
          <p>
            But {m > 1 ? <>6<sup>{m}</sup></> : "6"} times this is 0. So extend by {2 ** m} and by {3 ** m}: the fractions are {fr(b1, g1)} and {fr(b2, g2)}, and they fit without a factor. Now 1 = {minus(c1)} · {g1} {c2 < 0 ? "−" : "+"} {Math.abs(c2)} · {g2}, and the numerators give {minus(c1)} · {b1} {c2 < 0 ? "−" : "+"} {Math.abs(c2)} · {b2} = {minus(c1 * b1 + c2 * b2)}.
          </p>
        ) : (
          <p>The fractions fit without a factor, and nothing has to be repaired.</p>
        )}
        <p className="big">
          The element is {s}.
        </p>
        <p>
          Test: 2 · {s} and {a} are equal where 2 may be a denominator, modulo {n / (n % 8 === 0 ? 8 : n % 4 === 0 ? 4 : 2)}. And 3 · {s} and {b} are equal modulo {n / (n % 9 === 0 ? 9 : 3)}.
        </p>
      </div>
    </>
  );
}
