"use client";

import { useState, type ReactNode } from "react";
import { Choose, Scrub } from "../kit";
import { PRIMES, coefficients, matrix, rankAt, type Two } from "./ranks";
import "./near.css";

const GIVEN = [
  { name: "all different", r: [0, 1, 2] },
  { name: "one apart", r: [1, 1, 0] },
  { name: "all equal", r: [1, 1, 1] },
  { name: "all 0", r: [0, 0, 0] },
];
const Square = ({ e }: { e: Two }) => (
  <span className="rn-square">
    {e.map((v, i) => (
      <span key={i}>{v}</span>
    ))}
  </span>
);
const T = ["", <i key="1">T</i>, <i key="2">T²</i>];
/** 4 + 3T, without the terms that are 0. */
function polynomial(c: number[]) {
  const terms = c.flatMap((v, i) => (v ? [[v, i]] : []));
  return terms.map(([v, i], k): ReactNode => (
    <span key={i}>
      {k > 0 && " + "}
      {(v !== 1 || !i) && v}
      {T[i]}
    </span>
  ));
}

/** Over the remainders modulo 30 the reader chooses the ranks at 2, 3 and 5. */
export default function OwnRanks() {
  const [r, put] = useState([1, 2, 0]);
  const e = matrix(r);
  const c = coefficients(e);
  const equal = r.every((x) => x === r[0]);
  return (
    <>
      <p>Choose the rank at each of the three points of ℤ/30. A matrix with two rows and E² = E follows.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === r.join())} on={(i) => put(GIVEN[i].r)} label="Ranks to begin with" />
      <div className="rn-ranks">
        {PRIMES.map((p, i) => {
          const at = e.map((v) => v % p) as Two;
          return (
            <div key={p}>
              <p>
                at {p}: rank <Scrub value={r[i]} min={0} max={2} px={26} label={`The rank at ${p}`} on={(v) => put(r.map((x, j) => (j === i ? v : x)))} />
              </p>
              <Square e={at} />
              <p className="rn-power">{["1", "T", "T²"][rankAt(e, p)]}</p>
            </div>
          );
        })}
      </div>
      <div className="duo duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <div>
          <p className="lab">modulo 30</p>
          <p>
            <i>E</i> = <Square e={e} />
          </p>
          <p className="big">det(1 + (T − 1)E) = {polynomial(c)}</p>
        </div>
        <p>
          {equal
            ? `The rank is ${r[0]} everywhere. So one coefficient is 1, the others are 0, and the formula is a single power of T.`
            : `${c.filter(Boolean).join(" + ")} = ${c.reduce((x, y) => x + y)}, which is 1 modulo 30. ${c
                .flatMap((v, i) => (v ? [`${v} is 1 at ${PRIMES.filter((p) => v % p === 1).join(" and ")}, where the rank is ${i}`] : []))
                .join(". ")}. At the other points they are 0.`}
        </p>
      </div>
    </>
  );
}
