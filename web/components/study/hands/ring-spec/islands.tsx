"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { and, gcd, mod } from "../ring-quotient/integers";
import { primesIn, step } from "./spectrum";
import "../ring-quotient/cells.css";

const RINGS = [60, 36, 210, 64];

/** The points of ℤ/n: choose some of them, and find the idempotent that is 1 there and 0 elsewhere, and the two rings. */
export default function Islands() {
  const [{ at, on }, set] = useState({ at: 0, on: [2] });
  const n = RINGS[at];
  const points = primesIn(n);
  const mine = points.filter((p) => on.includes(p));
  const e = step(n, mine);
  // Re has n / gcd(e, n) elements.
  const size = e ? n / gcd(e, n) : 1;
  return (
    <>
      <p>
        A ring, and its points. Press the points at which <i>e</i> shall be 1. At the others it shall be 0.
      </p>
      <Choose names={RINGS.map((r) => `ℤ/${r}`)} at={at} on={(i) => set({ at: i, on: [2] })} label="Which ring" />
      <div className="places" style={{ "--n": points.length } as React.CSSProperties}>
        {points.map((p) => (
          <button key={p} type="button" aria-pressed={mine.includes(p)} data-on={mine.includes(p) ? "full" : undefined} onClick={() => set({ at, on: mine.includes(p) ? mine.filter((q) => q !== p) : [...mine, p] })}>
            <span>
              <small>at {p}</small>
              {mine.includes(p) ? 1 : 0}
            </span>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          e = {e}, and only this one.
        </p>
        <p>
          {e * e === e ? "It is equal to its square." : `${e} · ${e} = ${e * e}, and on division by ${n} this leaves ${mod(e * e, n)}.`}{" "}
          {size === 1 || size === n ? "All points are on one side, so nothing is split." : `So ℤ/${n} is a product of two rings with ${size} and ${n / size} elements. The first has the point${mine.length > 1 ? "s" : ""} ${and(mine)}, the second ${and(points.filter((p) => !mine.includes(p)))}.`}
        </p>
        <p>
          {points.length === 1
            ? "With a single point there are only two sets to choose, and the idempotents are 0 and 1."
            : `Every set of points can be chosen here. That makes ${Array(points.length).fill(2).join(" · ")} = ${2 ** points.length} idempotents.`}
        </p>
      </div>
    </>
  );
}
