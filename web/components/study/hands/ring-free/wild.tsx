"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod, poly, upTo } from "../ring-quotient/integers";
import Raised from "../ring-quotient/raised";
import { conflict, through } from "./count";
import "../ring-quotient/cells.css";

const SHAPES: [string, (a: number, n: number) => number][] = [
  ["1 at 0, and 0 elsewhere", (a) => (a ? 0 : 1)],
  ["0 and 1 exchanged", (a) => (a < 2 ? 1 - a : a)],
  ["one step further", (a, n) => mod(a + 1, n)],
  ["every value 1", () => 1],
];
const shape = (i: number, n: number) => upTo(n).map((a) => SHAPES[i][1](a, n));

/** Any values on a clock with 2 to 7 hours: a polynomial that has them, or two hours at which no polynomial can have them. With 8 hours there can be neither. */
export default function Wild() {
  const [h, set] = useState([3, 0, 1, 1, 4]);
  const n = h.length;
  const [p, bad] = [through(h), conflict(h)];
  const prime = upTo(n).every((d) => d < 2 || n % d);
  return (
    <>
      <p>
        My clock has <Scrub value={n} min={2} max={7} px={30} label="How many hours" on={(m) => set(upTo(m).map((a) => mod(h[a] ?? 0, m)))} /> hours. Press an hour to raise the value beside it.
      </p>
      <Choose names={SHAPES.map(([name]) => name)} at={SHAPES.findIndex((_, i) => `${shape(i, n)}` === `${h}`)} on={(i) => set(shape(i, n))} label="Values to begin with" />
      <div className="places" style={{ "--n": n } as React.CSSProperties}>
        {h.map((v, a) => (
          <button key={a} type="button" aria-label={`The value at ${a} is ${v}`} data-on={bad && (a === bad.a || a === bad.b) ? "part" : undefined} onClick={() => set(h.map((w, b) => (a === b ? mod(w + 1, n) : w)))}>
            <span>
              <small>at {a}</small>
              {v}
            </span>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big"><Raised>{p ? `${poly(p)} has these values.` : "No polynomial has these values."}</Raised></p>
        <p>
          <Raised>{p
            ? prime
              ? `A clock with ${n} hours is a field, so there had to be one. It is the only one that is 0 or of degree less than ${n}. The others arise from it by adding multiples of X${"²³⁴⁵⁶⁷"[n - 2]} − X.`
              : `A clock with ${n} hours is no field, so this was not sure beforehand. Change one value, and it may be over.`
            : bad ? `The hours ${bad.a} and ${bad.b} are the same modulo ${bad.g}, and ${bad.g} divides ${n}. So the two values of a polynomial there are the same modulo ${bad.g} as well. But ${h[bad.a]} and ${h[bad.b]} are not.` : ""}</Raised>
        </p>
      </div>
    </>
  );
}
