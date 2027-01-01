"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { ratio } from "./seq";

type Five = { a: number; b: number; c: number; p: number; q: number };
const GIVEN: (Five & { name: string })[] = [
  { name: "3 and 2", a: 3, b: 5, c: 2, p: 1, q: 4 },
  { name: "another middle", a: 3, b: -4, c: 2, p: 1, q: 4 },
  { name: "0 above", a: 0, b: 5, c: 2, p: 1, q: 4 },
  { name: "0 below", a: 3, b: 5, c: 0, p: 1, q: 4 },
];

/** Two equations of the reader's own: a first try, its error, and the repair from the left. */
export default function Repair() {
  const [v, set] = useState<Five>(GIVEN[1]);
  const { a, b, c, p, q } = v;
  const num = (key: keyof Five, label: string) => <Scrub value={v[key]} min={-9} max={9} label={label} on={(k) => set({ a, b, c, p, q, [key]: k })} />;
  // The first try is x = 0 and y = q/c, or y = 0 if c = 0. All in units of 1/c.
  const y = c ? ratio(q, c) : "0";
  const got = c ? ratio(b * q, c) : "0";
  const miss = c ? p * c - b * q : p;
  const d = c || 1;
  const begin = c !== 0 || q === 0;
  const fixed = a !== 0 || miss === 0;
  return (
    <>
      <p>
        {num("a", "The number before x")} · x + {num("b", "The number before y")} · y = {num("p", "The right side above")}
        <br />
        {num("c", "The number before y below")} · y = {num("q", "The right side below")}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b && g.c === c && g.p === p && g.q === q)} on={(i) => set(GIVEN[i])} label="Equations to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p>{c ? `Below: y = ${y}.` : q ? `Below stands 0 = ${signed(q)}. One cannot even begin.` : "Below stands 0 = 0. Every y is allowed, and I take y = 0."}</p>
        {begin && (
          <p>
            Try x = 0. Above this gives {got}. {miss ? `Not yet right: ${ratio(miss, d)} is missing.` : "This is right at once."}{" "}
            {miss ? (a ? `So x = ${ratio(miss, d * a)} repairs it, and below nothing changes.` : "But x is multiplied by 0, so it can repair nothing.") : ""}
          </p>
        )}
        <p className="big">{begin && fixed ? `x = ${miss ? ratio(miss, d * a) : 0}, y = ${y}` : begin && !c && b ? `x = 0, y = ${ratio(p, b)}` : "There is no solution."}</p>
        <p>
          {a && c
            ? `This works for all right sides, because ${signed(a)} and ${signed(c)} are not 0. The number ${signed(b)} changes the solution, but not that there is exactly one.`
            : begin && !fixed && !c && b
              ? `Another y did it, only thanks to the ${signed(b)} in the middle. The theorem does not promise this, for with both ends 0 not every right side can be reached.`
              : `One of the ends is 0, so the theorem says nothing. ${begin && fixed ? "This right side is reached, and in more than one way." : "For other right sides there may be a solution."}`}
        </p>
      </div>
    </>
  );
}
