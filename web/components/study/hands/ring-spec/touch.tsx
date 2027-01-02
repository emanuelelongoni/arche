"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { and } from "../ring-quotient/integers";
import "../ring-quotient/cells.css";

const FEW = [2, 3, 5, 7, 11, 13];
// 0 stands for the ideal (0), and 17 for all prime numbers from 17 on.
const ALL = [0, ...FEW, 17];
const GIVEN = [
  { name: "3, 5 and 7", on: [3, 5, 7] },
  { name: "all from 17 on", on: [17] },
  { name: "only (0)", on: [0] },
  { name: "nothing", on: [] },
];

/** A set of prime ideals of the integers that the reader puts together, and all the points that touch it. */
export default function Touch() {
  const [on, set] = useState(GIVEN[0].on);
  const every = on.includes(0) || on.includes(17);
  const mine = on.filter((p) => p);
  const flip = (p: number) => set(on.includes(p) ? on.filter((q) => q !== p) : ALL.filter((q) => q === p || on.includes(q)));
  const product = mine.reduce((x, p) => x * p, 1);
  return (
    <>
      <p>Press points to put them into the set or to take them out. The light ones touch it from outside.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.on.join() === on.join())} on={(i) => set(GIVEN[i].on)} label="A set to begin with" />
      <div className="places" style={{ "--n": 8, "--few": 4 } as React.CSSProperties}>
        {ALL.map((p) => (
          <button key={p} type="button" aria-pressed={on.includes(p)} aria-label={p === 17 ? "all prime numbers from 17 on" : `the point (${p})`} data-on={on.includes(p) ? "full" : every ? "part" : undefined} onClick={() => flip(p)}>
            {p === 17 ? "17, 19, …" : `(${p})`}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{every ? (on.length === ALL.length ? "The set has every point." : "Every point touches the set.") : on.length ? "Only its own points touch the set." : "Nothing touches the empty set."}</p>
        <p>
          {on.includes(0)
            ? "Only the integer 0 is zero at (0), and 0 is zero everywhere. So there is no witness against any point."
            : every
              ? "Only the integer 0 is divisible by infinitely many prime numbers, and 0 is zero everywhere. So there is no witness against any point."
              : on.length
                ? `The witness is ${mine.length > 1 ? `${mine.join(" · ")} = ${product}` : product}. It is zero at ${and(mine.map((p) => `(${p})`))} and at no other point.`
                : "The witness is 1. It is zero at all points of the empty set, for there are none, and it is zero at no point at all."}
        </p>
        <p>{every ? (on.length === ALL.length ? "It is closed." : "So the set is not closed. Its closure is the whole space.") : on.length ? "So the set is closed." : "So the empty set is closed."}</p>
      </div>
    </>
  );
}
