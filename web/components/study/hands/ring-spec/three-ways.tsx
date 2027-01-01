"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, gcd, minus } from "../ring-quotient/integers";
import { equation, inWords, primesIn } from "./spectrum";
import "../ring-quotient/cells.css";

const GIVEN = [
  [12, 20, 45],
  [21, 26, 33],
  [18, 30, 42],
  [8, 9, 1],
];
const L = ["a", "b", "c"];

/** Three denominators: a formula that gives r from its three numerators, or a fraction that can be written in all three ways. */
export default function ThreeWays() {
  const [f, set] = useState(GIVEN[0]);
  const [r, to] = useState(4);
  const { g, c } = equation(f);
  const s = r * g; // r = s/g; the numerators are f·r.
  const top = f.map((v) => (v / g) * r);
  const [x, y] = [r / gcd(r, g), g / gcd(r, g)];
  return (
    <>
      <p>
        My denominators are{" "}
        {f.map((v, i) => (
          <span key={i}>
            <Scrub value={v} min={1} max={120} label={`Denominator ${i + 1}`} on={(w) => set(f.map((q, j) => (j === i ? w : q)))} />
            {[", ", " and ", "."][i]}
          </span>
        ))}{" "}
        Is a number whole that can be written with each of them?
      </p>
      <Choose names={GIVEN.map((q) => q.join(", "))} at={GIVEN.findIndex((q) => q.join() === f.join())} on={(i) => set(GIVEN[i])} label="Three denominators to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p className="big">
          {g === 1 ? (
            <>
              Yes, and <i>r</i> = <i>{inWords(c, L)}</i>.
            </>
          ) : (
            `Not always. ${`1/${g}`} can be written with all three.`
          )}
        </p>
        <p>{f.includes(1) ? "One denominator is 1, so there is nothing to show." : g === 1 ? `For ${inWords(c, f)} = 1, and each term takes one denominator away.` : `The denominators are all zero at ${and(primesIn(g))}. The best combination is ${inWords(c, f)} = ${g}.`}</p>
        <p>
          Try <i>r</i> = <Scrub value={r} min={-12} max={12} label="The numerator of r" on={to} />
          {g > 1 && `/${g}`}
          {g > 1 && gcd(r, g) > 1 && ` = ${minus(x)}${y > 1 ? `/${y}` : ""}`}. Then <i>a</i> = {minus(top[0])}, <i>b</i> = {minus(top[1])} and <i>c</i> = {minus(top[2])}
          {f.includes(1) ? (
            "."
          ) : g === 1 ? (
            <>
              , and {inWords(c, L)} = {c.map((k, i) => [k * top[i], k] as const).filter(([, k]) => k).map(([v], i) => (i ? (v < 0 ? ` − ${-v}` : ` + ${v}`) : minus(v))).join("")} = {minus(s)}.
            </>
          ) : y > 1 ? (
            ", all whole, but r is not."
          ) : (
            ". This time r is whole."
          )}
        </p>
      </div>
    </>
  );
}
