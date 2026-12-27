"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and } from "../ring-quotient/integers";
import { equation, inWords, primesIn } from "./spectrum";
import "../ring-quotient/cells.css";

const GIVEN = [
  [12, 20, 45],
  [12, 20, 50],
  [21, 26, 55],
  [30, 42, 70],
];
const FEW = [2, 3, 5, 7, 11, 13];

/** Three integers: either a point at which all are zero, or an equation that shows that there is none. */
export default function Equation() {
  const [f, set] = useState(GIVEN[0]);
  const { g, c } = equation(f);
  const common = primesIn(g);
  // The prime divisors of the three numbers that the columns do not show.
  const more = [...new Set(f.flatMap(primesIn))].filter((p) => p > 13).sort((a, b) => a - b);
  return (
    <>
      <p>
        My three numbers are{" "}
        {f.map((v, i) => (
          <span key={i}>
            <Scrub value={v} min={1} max={240} label={`Number ${i + 1}`} on={(w) => set(f.map((x, j) => (j === i ? w : x)))} />
            {["," + " ", " and ", "."][i]}
          </span>
        ))}{" "}
        The dark places are the zeros.
      </p>
      <Choose names={GIVEN.map((x) => x.join(", "))} at={GIVEN.findIndex((x) => x.join() === f.join())} on={(i) => set(GIVEN[i])} label="Three numbers to begin with" />
      <div className="places" style={{ "--n": 7 } as React.CSSProperties}>
        <span className="places__name">at</span>
        {FEW.map((p) => (
          <span key={p} className="places__name">
            {p}
          </span>
        ))}
        {f.map((v, i) => [
          <span key={i} className="places__name">
            {v}
          </span>,
          ...FEW.map((p) => (
            <span key={`${i} ${p}`} data-on={v % p ? undefined : "full"}>
              {v % p}
            </span>
          )),
        ])}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{f.includes(1) ? "1 is among them." : g === 1 ? `${inWords(c, f)} = 1` : `All three are zero at ${and(common)}.`}</p>
        <p>
          {f.includes(1)
            ? "It is zero nowhere, so there is no common zero."
            : g === 1
            ? "At a common zero the left side would be 0. So this line shows that there is none, without a word about prime numbers."
            : `Every combination of them is a multiple of ${g}, so none is 1. The smallest positive one is ${inWords(c, f)} = ${g}.`}
          {more.length > 0 && ` Outside the columns there ${more.length > 1 ? "are zeros" : "is a zero"} at ${and(more)}.`}
        </p>
      </div>
    </>
  );
}
