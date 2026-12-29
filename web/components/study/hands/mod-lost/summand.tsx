"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { back, divisors, hours, mod } from "../mod-scalars/hours";
import { and, count } from "../mod-scalars/parts";
import "./summand.css";

const GIVEN = [
  [10, 2],
  [4, 2],
  [12, 3],
  [12, 2],
  [18, 9],
];

/** The clock with n hours, sorted by remainders modulo m and modulo n/m: is there an hour to which 1 can go back? */
export default function Summand() {
  const [[n, m], set] = useState([10, 2]);
  const l = n / m;
  const e = back(n, m);
  const d = gcd(l, m);
  const all = divisors(n);
  const over = hours(l).map((k) => mod(1 + k * m, n)).sort((a, b) => a - b);
  // A clock with fewer hours keeps the divisor if it can, and otherwise takes the smallest one other than 1.
  const resize = (v: number) => set([v, v % m === 0 ? m : divisors(v)[1]]);
  return (
    <>
      <p>
        The ring is ℤ/<Scrub value={n} min={2} max={24} px={20} label="The number n" on={resize} />, and the module is the clock with {count(m, "hour")}.
      </p>
      <Choose names={GIVEN.map(([a, b]) => `${b} hours over ℤ/${a}`)} at={GIVEN.findIndex(([a, b]) => a === n && b === m)} on={(i) => set([GIVEN[i][0], GIVEN[i][1]])} label="An example to begin with" />
      <div className="duo">
        <div>
          <div className="sorted" role="img" aria-label={`The numbers from 0 to ${n - 1}, in columns by their remainder modulo ${m} and in rows by their remainder modulo ${l}`} style={{ "--m": m } as CSSProperties}>
            {hours(l * m).map((k) => {
              const [r, c] = [Math.floor(k / m), k % m];
              const here = hours(n).filter((h) => h % m === c && h % l === r);
              const goal = r === 0 && c === mod(1, m);
              return (
                <span key={k} data-goal={goal || undefined} data-row={r === 0 || undefined}>
                  {here.length > 2 ? `${here[0]}, …` : here.join(", ")}
                </span>
              );
            })}
          </div>
          <p className="lab">
            Columns: remainders modulo {m}. Rows: remainders modulo {l}.
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          <div className="hands__acts">
            Another module:
            <Choose names={all.map((v) => `${v}`)} at={all.indexOf(m)} on={(i) => set([n, all[i]])} label="Hours of the module" />
          </div>
          <p>
            {m === 1 ? "Modulo 1 there is only one remainder, 0, and so every number lies over 1. " : ""}
            Over 1 {l === 1 ? "lies the hour" : "lie the hours"} {over.length > 6 ? `${over.slice(0, 4).join(", ")}, … , ${over.at(-1)}` : and(over)}. The first row holds what {m} kills.
          </p>
          {e >= 0 ? (
            <>
              <p className="big">{e} is in both. The module is projective.</p>
              <p>
                {e} · {e} = {e * e}
                {e * e === e ? "" : `, and this is ${e} modulo ${n}`}. To lift a map, take anything over the image of 1 and multiply it by {e}.
              </p>
            </>
          ) : (
            <>
              <p className="big">No hour is in both. The module is not projective.</p>
              <p>
                What {m} kills are the multiples of {l}. The common factor {d} of {m} and {l} divides all of them, and it divides none of the hours over 1.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
