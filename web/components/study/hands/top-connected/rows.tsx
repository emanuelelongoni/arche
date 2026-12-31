"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { lcm, meets, shared } from "./steps";
import "./rows.css";

const GIVEN = [
  { name: "7 and 4", v: [7, 10, 4, 15, 7] },
  { name: "1 and 2", v: [1, 6, 2, 9, 5] },
  { name: "two rows that meet", v: [5, 6, 2, 9, 7] },
];

/** Two rows in two colours, and a number that would need both. */
export default function Rows() {
  const [v, set] = useState(GIVEN[0].v);
  const [a, b, c, d, e] = v;
  const put = (i: number) => (x: number) => set(v.map((w, j) => (j === i ? x : w)));
  const num = (i: number, label: string, max: number) => <Scrub value={v[i]} min={1} max={max} label={label} on={put(i)} />;
  const m = lcm(b, d);
  const bad = gcd(a, b) > 1 ? [a, b] : gcd(c, d) > 1 ? [c, d] : gcd(m, e) > 1 ? [m, e] : null;
  const both = shared(a, b, c, d);
  const [i, j] = bad ? [0, 0] : [meets(m, e, a, b), meets(m, e, c, d)];
  const row = [0, 1, 2, 3, i - 1, i, j - 1, j].filter((k) => k >= 0);
  const colour = (x: number) => (x >= a && (x - a) % b === 0 ? "is-a" : x >= c && (x - c) % d === 0 ? "is-b" : "");
  const ks = [...new Set(row)].sort((p, q) => p - q);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.join() === v.join())} on={(k) => set(GIVEN[k].v)} label="Two rows to begin with" />
      <p>
        The number {num(0, "The first green number", 20)} is green and has chosen the step {num(1, "Its step", 20)}. The number {num(2, "The first orange number", 20)} is orange and has chosen the step {num(3, "Its step", 20)}. What colour has {m}? Let it choose the step {num(4, "The step of the last number", 40)}.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.4em" } as React.CSSProperties}>
        {bad ? (
          <>
            <p className="big">
              {bad[0]} may not choose {bad[1]}.
            </p>
            <p>Both are divisible by {gcd(bad[0], bad[1])}. {bad[0] === m && bad[1] === e && gcd(a, b) === 1 && gcd(c, d) === 1 ? "Choose a last step that has no common factor greater than 1 with either of the first two steps. The step 1 always works." : "Pull one of them."}</p>
          </>
        ) : both ? (
          <>
            <p className="big">The two rows meet at {both}.</p>
            <p>So {both} would be green and orange. There is no need to look at {m}.</p>
          </>
        ) : (
          <>
            <p className="big">
              {m} would have to be green and orange.
            </p>
            <p className="rowline">
              {ks.map((k, n) => (
                <span key={k}>
                  {n > 0 && k > ks[n - 1] + 1 && <i>… </i>}
                  <b className={colour(m + k * e)}>{m + k * e}</b>{" "}
                </span>
              ))}
              <i>…</i>
            </p>
            <p>
              {m + i * e} = {a} + {(m + i * e - a) / b} · {b} is green, and {m + j * e} = {c} + {(m + j * e - c) / d} · {d} is orange.
            </p>
          </>
        )}
      </div>
    </>
  );
}
