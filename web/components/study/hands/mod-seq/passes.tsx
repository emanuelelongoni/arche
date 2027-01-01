"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { passes } from "./seq";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 16, a: 2, b: 4 },
  { n: 16, a: 4, b: 8 },
  { n: 15, a: 3, b: 5 },
  { n: 20, a: 4, b: 2 },
];

/** Two arrows on one clock: which hours arrive, which die, and which half of exactness is true. */
export default function Passes() {
  const [{ n, a, b }, set] = useState(GIVEN[0]);
  const all = passes(n, a, b);
  const lives = all.findIndex((h) => h.arrives && !h.dies);
  const alone = all.findIndex((h) => h.dies && !h.arrives);
  const came = all.filter((h) => h.arrives).length;
  const dead = all.filter((h) => h.dies).length;
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={1} max={24} label="How many hours" on={(v) => set({ n: v, a, b })} /> hours the first arrow multiplies by <Scrub value={a} min={0} max={24} label="The first arrow" on={(v) => set({ n, a: v, b })} /> and the second by <Scrub value={b} min={0} max={24} label="The second arrow" on={(v) => set({ n, a, b: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => `${g.n} hours, ${g.a} and ${g.b}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a && g.b === b)} on={(i) => set(GIVEN[i])} label="A clock and two arrows to begin with" />
      <div className="places" style={{ "--n": 8, "--few": 4 } as React.CSSProperties}>
        {all.map((h, x) => (
          <span key={x} data-on={h.arrives ? (h.dies ? "full" : "part") : h.dies ? "none" : undefined}>
            <span>
              {x}
              <small>{h.arrives ? (h.dies ? "both" : "arrives") : h.dies ? "dies" : " "}</small>
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{lives < 0 && alone < 0 ? "Exact: what arrives is what dies." : lives < 0 ? "Only the first half is true." : alone < 0 ? "Only the second half is true." : "Neither half is true."}</p>
        <p>
          {lives < 0 ? "Everything that arrives dies." : `${lives} arrives and does not die, for ${b} · ${lives} = ${b * lives} is not a multiple of ${n}.`}{" "}
          {alone < 0 ? "Nothing dies except what has arrived." : `${alone} dies and has not arrived.`}
        </p>
        <p>
          {came === 1 ? "1 hour arrives" : `${came} hours arrive`}, and {dead === 1 ? "1 dies" : `${dead} die`}.
        </p>
      </div>
    </>
  );
}
