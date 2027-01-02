"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { minus, poly } from "../ring-quotient/integers";
import Raised from "../ring-quotient/raised";
import { at, digits } from "./count";

const GIVEN = [
  { name: "X³ + 5X + 2", c: [2, 5, 0, 1] },
  { name: "larger coefficients", c: [7, 0, 9, 8] },
  { name: "one below zero", c: [2, -1, 3, 0] },
  { name: "only a number", c: [6, 0, 0, 0] },
];

/** The game of two questions with the reader's own polynomial: the digits name it, unless a coefficient is negative.
 * Then the digits give other coefficients, all from 0 to base - 1: each time one borrows, the base is added in one place and 1 taken off in the next. So their sum is larger than the value at 1, and the reader sees that it does not fit. */
export default function NameIt() {
  const [c, set] = useState(GIVEN[0].c);
  const one = at(c, 1);
  let base = 10;
  while (base <= Math.abs(one)) base *= 10;
  const value = at(c, base);
  const named = value < 0 ? null : digits(value, base);
  const right = named && poly(named) === poly(c);
  return (
    <>
      <p>
        You think of{" "}
        {[3, 2, 1, 0].map((k) => (
          <span key={k}>
            {k < 3 ? " + " : ""}
            <Scrub value={c[k]} min={-3} max={9} label={k ? `The coefficient of X to the power ${k}` : "The constant coefficient"} on={(v) => set(c.map((w, i) => (i === k ? v : w)))} />
            {k > 0 && <i>X</i>}
            {k > 1 && <sup>{k}</sup>}
          </span>
        ))}
        .
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => `${g.c}` === `${c}`)} on={(i) => set(GIVEN[i].c)} label="A polynomial to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p>
          <i>The value at 1?</i> {minus(one)}. {one < 0 ? `This is negative, so you have used a negative coefficient. I ask at ${base} all the same.` : base === 10 ? "Then the next question is at 10." : `This is more than 9, so I ask at ${base}, where a coefficient has room for ${`${base}`.length - 1} digits if none is negative.`}
        </p>
        <p>
          <i>The value at {base}?</i> {minus(value)}.
        </p>
        <p className="big">
          <Raised>{!named ? "That is negative, and my rule does not work." : `My rule gives ${poly(named)}.`}</Raised>
        </p>
        <p>
          {!named
            ? "If no coefficient were negative, the value would not be negative either. So you have used a negative one, and my rule does not find your polynomial."
            : right
              ? base === 10
                ? "Right. The digits are the coefficients."
                : "Right. Take the digits in groups of two from the right, with zeros in front where digits are missing. The groups are the coefficients."
              : `Wrong. My polynomial has the same value at ${base}, for I read it off there. But at 1 it is ${at(named, 1)}, not ${minus(one)}. So I notice that you have used a negative coefficient. The digits do not always show me which one.`}
        </p>
      </div>
    </>
  );
}
