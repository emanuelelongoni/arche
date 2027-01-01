"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, lcm, upTo } from "../ring-quotient/integers";
import { period } from "./acts";
import "../ring-quotient/cells.css";

const GIVEN = [
  { m: 3, n: 4, a: 1, b: 1 },
  { m: 2, n: 4, a: 1, b: 1 },
  { m: 3, n: 5, a: 2, b: 4 },
  { m: 5, n: 6, a: 1, b: 2 },
];

/** Two clocks that go together: which pairs of hours one pair reaches, and after how many steps. */
export default function Together() {
  const [{ m, n, a, b }, set] = useState(GIVEN[0]);
  const last = lcm(period(a, m), period(b, n));
  const when = new Map(upTo(last).map((k) => [`${(k * a) % m} ${(k * b) % n}`, k]));
  const best = lcm(m, n);
  const all = last === m * n;
  const clamp = (v: typeof GIVEN[0]) => set({ ...v, a: Math.min(v.a, v.m - 1), b: Math.min(v.b, v.n - 1) });
  return (
    <>
      <p>
        One clock has <Scrub value={m} min={2} max={6} label="The hours of the first clock" on={(v) => clamp({ m: v, n, a, b })} /> hours, the other <Scrub value={n} min={2} max={8} label="The hours of the second clock" on={(v) => clamp({ m, n: v, a, b })} />. In one step the first goes on by <Scrub value={a} min={0} max={m - 1} label="The step of the first clock" on={(v) => set({ m, n, a: v, b })} />, the second by <Scrub value={b} min={0} max={n - 1} label="The step of the second clock" on={(v) => set({ m, n, a, b: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => `${g.m} and ${g.n} hours`)} at={GIVEN.findIndex((g) => g.m === m && g.n === n && g.a === a && g.b === b)} on={(i) => set(GIVEN[i])} label="Two clocks to begin with" />
      <div className="places" style={{ "--n": n } as React.CSSProperties}>
        {upTo(m * n).map((i) => {
          const k = when.get(`${Math.floor(i / n)} ${i % n}`);
          return (
            <span key={i} data-on={k === undefined ? undefined : k ? "part" : "full"}>
              {k ?? ""}
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>The row is the hour of the first clock and the column that of the second. Where both come to show a place, the number of steps until the first time stands there. The other places are never reached.</p>
        <p className="big">{all ? `This one pair generates all ${m * n} positions.` : `This pair generates ${last} of the ${m * n} positions.`}</p>
        <p>
          {all
            ? `Both clocks are back at 0 for the first time after ${last} steps.`
            : gcd(m, n) === 1
              ? "Another pair does better, for example the one with the steps 1 and 1."
              : `No pair does better than ${best}, for after ${best} steps both clocks are back, whatever the steps are.${last < best ? " The steps 1 and 1 reach so many." : ""}`}
        </p>
      </div>
    </>
  );
}
