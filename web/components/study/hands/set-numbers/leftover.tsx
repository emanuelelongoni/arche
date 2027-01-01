"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";

const nines = (n: number) => `0.${"9".repeat(n)}`;
const times = (k: number) => (k ? `1${"0".repeat(k)}d` : "d");

/** Whoever sits on the first side of the table names what is left over, and looks what becomes of 1 − d. */
export default function Leftover() {
  const [{ kind, digits, k }, set] = useState({ kind: 0, digits: 3, k: 0 });
  const put = (change: object) => set({ kind, digits, k, ...change });
  const D = 7 * 10 ** (digits - 1);
  return (
    <>
      <p>You say that something is left over. What shall it be?</p>
      <Choose names={["a fraction", <>smaller than every 1⁄10<sup>n</sup></>, "nothing"]} at={kind} on={(i) => put({ kind: i, k: 0 })} label="What is left over" />
      <p style={{ minHeight: "3.2em" }}>
        {kind === 0 ? (
          <>
            d = <Scrub value={digits} min={1} max={9} px={26} label="How small d is" show={(v) => `1⁄${(7 * 10 ** (v - 1)).toLocaleString("en").replaceAll(",", " ")}`} on={(v) => put({ digits: v })} />
          </>
        ) : kind === 1 ? (
          "You live in an ordered field with a positive d that is smaller than 1⁄10, than 1⁄100, and so on."
        ) : (
          "d = 0, in any ordered field."
        )}
      </p>
      <div className="duo__say" style={{ "--say": "11.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{kind === 0 ? `${nines(digits)} is already above 1 − d.` : kind === 1 ? `1 − ${times(k)} is above every member of the list${k ? ", and it is smaller than before" : ""}.` : "1 is above every member of the list."}</p>
        <p>
          {kind === 0
            ? `For from this member to 1 there is only 1⁄${(10 ** digits).toLocaleString("en").replaceAll(",", " ")}, and your d is larger, since ${D.toLocaleString("en").replaceAll(",", " ")} is less than ${(10 ** digits).toLocaleString("en").replaceAll(",", " ")}. So 1 − d is not even an upper bound. Take a smaller d, and it will happen later.`
            : kind === 1
              ? <>So it is an upper bound. But it is not the least one, for 1 − {times(k + 1)} is an upper bound too: {times(k + 1)} is still smaller than every 1⁄10<sup>n</sup>. Your 0.999… has no place to stay.</>
              : "Is there a smaller upper bound? Not among the real numbers, for there each smaller number is 1 − d with some d > 0, and some member of the list is above it. So 0.999… is 1. But in the field with the tiny d there are smaller ones, and none of them is the least."}
        </p>
      </div>
      <p className="hands__acts" style={{ visibility: kind === 1 ? undefined : "hidden" }}>
        <button type="button" className="btn btn--primary" disabled={k === 6} onClick={() => put({ k: k + 1 })}>
          Take the smaller one
        </button>
      </p>
    </>
  );
}
