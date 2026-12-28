"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, upTo } from "../ring-quotient/integers";
import { over1 } from "./seq";
import "../ring-quotient/cells.css";

const GIVEN = [
  { m: 4, n: 3 },
  { m: 4, n: 2 },
  { m: 2, n: 7 },
  { m: 6, n: 4 },
];

/** A clock with mn hours and two small ones: which hours each pair of positions means, and whether there is a section. */
export default function TwoClocks() {
  const [{ m, n }, set] = useState(GIVEN[3]);
  const g = gcd(m, n);
  const [b] = over1(m, n);
  const N = m * n;
  return (
    <>
      <p>
        A clock with <Scrub value={m} min={1} max={6} label="The hours of the first small clock" on={(v) => set({ m: v, n })} /> · <Scrub value={n} min={1} max={8} label="The hours of the second small clock" on={(v) => set({ m, n: v })} /> = {N} hours is replaced by two small ones. Each row is a position of the first, with {m} {m === 1 ? "hour" : "hours"}, and each column one of the second, with {n}. In the places stand the hours that fit.
      </p>
      <Choose names={GIVEN.map((v) => `${v.m} and ${v.n}`)} at={GIVEN.findIndex((v) => v.m === m && v.n === n)} on={(i) => set(GIVEN[i])} label="Two clocks to begin with" />
      <div className="places" style={{ "--n": n, "--few": n } as React.CSSProperties}>
        {upTo(N).map((i) => {
          const fit = upTo(N).filter((h) => h % m === Math.floor(i / n) && h % n === i % n);
          return (
            <span key={i} data-on={fit.length ? (g === 1 && fit[0] === b ? "full" : "part") : "none"}>
              <span>
                {fit[0] ?? ""}
                {fit.length > 1 && <small>{fit.length > 2 ? `and ${fit.length - 1} more` : `and ${fit[1]}`}</small>}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{g === 1 ? "The two clocks tell the time." : "The two clocks do not tell the time."}</p>
        <p>
          {g === 1
            ? n === 1
              ? "The second clock has only one position, and the first clock is the old one."
              : `The hour ${b} stands over 1: it leaves the remainder 1 on division by ${n}, and ${n} · ${b} = ${n * b} is a multiple of ${N}. So the multiples of ${b} are the way back.`
            : `Each position that occurs fits ${g} hours, and the others never occur. An hour over 1 has the form 1 + ${n}k. If ${n} times it were a multiple of ${N}, it would be a multiple of ${m}. But ${g} divides ${m} and ${n}, and not 1 + ${n}k.`}
        </p>
      </div>
    </>
  );
}
