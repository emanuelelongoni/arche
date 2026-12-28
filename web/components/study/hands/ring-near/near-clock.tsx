"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../ring-quotient/integers";
import { partAt } from "./primes";
import "../ring-quotient/cells.css";

const POINTS = [2, 3, 5, 7, 0];
const NAMES = ["near 2", "near 3", "near 5", "near 7", "near {0}"];

/** The hours on a clock near a prime ideal of the integers: which disappear, what kills them, and what is left. */
export default function NearClock() {
  const [n, to] = useState(20);
  const [at, set] = useState(0);
  const p = POINTS[at];
  const left = partAt(n, p);
  const kills = n / left;
  return (
    <>
      <p>
        My clock has <Scrub value={n} min={1} max={36} label="How many hours" on={to} /> hours. I look at it
      </p>
      <Choose names={NAMES} at={at} on={set} label="Which point" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(n).map((x) => (
          <span key={x} data-on={x % left === 0 ? "none" : "part"}>
            <span>
              {x}
              <small>↦ {x % left}</small>
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{left === 1 ? "Every hour disappears." : left === n ? `Only 0 disappears, and all of ℤ/${n} is left.` : `The multiples of ${left} disappear, and ℤ/${left} is left.`}</p>
        <p>
          {p ? `Every number that ${p} does not divide may be a denominator. ` : "Every number except 0 may be a denominator. "}
          {n === 1
            ? "But this clock has only the hour 0."
            : left === n
              ? `Such a number has an inverse modulo ${n}, so it kills nothing but 0.`
              : left === 1
                ? `So ${n} may be one, and it kills every hour.`
                : `So ${kills} may be one, and ${kills} · ${left} = ${n} is 0 on the clock. Hours that differ by a multiple of ${left} become equal.`}
        </p>
      </div>
    </>
  );
}
