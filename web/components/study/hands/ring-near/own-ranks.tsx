"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { and, gcd } from "../ring-quotient/integers";
import { FEW, diagonal, minors, primesOf, rank } from "./primes";
import "../ring-quotient/cells.css";

const GIVEN = [
  { name: "drops at 2 and 3", m: [1, 5, 1, 1, -1, 7] },
  { name: "drops nowhere", m: [2, 1, 0, 3, 0, 1] },
  { name: "rank 1", m: [2, -4, 6, 3, -6, 9] },
  { name: "drops to 0", m: [5, 0, 5, 0, 5, 5] },
];

/** A matrix with two rows: its minors, and its rank modulo prime numbers and over the fractions. */
function Small() {
  const [m, set] = useState(GIVEN[0].m);
  const [least, real] = [minors(m), rank(m)];
  const g = real === 2 ? least.reduce(gcd, 0) : m.reduce(gcd, 0);
  const drops = primesOf(g);
  const none = g === 1 ? " No prime number does." : "";
  const row = (from: number) => [0, 1, 2].map((j) => <Scrub key={j} value={m[from + j]} min={-9} max={9} label={`Row ${from ? 2 : 1}, column ${j + 1}`} on={(v) => set(m.map((w, i) => (i === from + j ? v : w)))} />);
  return (
    <>
      <div className="places" style={{ "--n": 3 } as React.CSSProperties}>
        {[...row(0), ...row(3)].map((s, i) => (
          <span key={i}>{s}</span>
        ))}
      </div>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => `${x.m}` === `${m}`)} on={(i) => set(GIVEN[i].m)} label="A matrix to begin with" />
      <p>
        The minors of size 2 are {and(least.map(signed))}. The rank at each point:
      </p>
      <div className="places" style={{ "--n": 7, "--few": 4 } as React.CSSProperties}>
        {[0, ...FEW].map((p) => (
          <span key={p} data-on={rank(m, p) < real ? "part" : undefined}>
            <span>
              <small>{p ? `mod ${p}` : "over ℚ"}</small>
              {rank(m, p)}
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{!real ? "Everything is 0, and so is every rank." : drops.length ? `The rank drops at ${and(drops)}, and nowhere else.` : "The rank is the same at every point."}</p>
        <p>
          {!real
            ? "There is nothing that could drop."
            : real === 2
              ? `It is less than 2 modulo a prime number exactly if this number divides all three minors, that is, if it divides ${g}.${none}`
              : `All minors of size 2 are 0. The rank drops to 0 exactly where the prime number divides all six entries, that is, where it divides ${g}.${none}`}
        </p>
      </div>
    </>
  );
}

const TOLD = [
  { name: "the matrix from above", r: [40, 42, 39], real: 50 },
  { name: "no less than 42", r: [40, 42, 39], real: 41 },
  { name: "full over ℝ, 0 mod 2, 3 and 5", r: [0, 0, 0], real: 100 },
  { name: "all the same", r: [60, 60, 60], real: 60 },
];
/** Any ranks modulo 2, 3 and 5, any rank over the real numbers, and a diagonal matrix that has them all. */
function Told() {
  const [{ r, real }, set] = useState<{ r: number[]; real: number }>(TOLD[0]);
  const max = Math.max(...r);
  const ok = real >= max;
  const parts = [...diagonal(r, real), ...(real < 100 ? [[100 - real, 0]] : [])];
  return (
    <>
      <p>
        My matrix has 100 rows and columns, and the rank{" "}
        {[2, 3, 5].map((p, i) => (
          <span key={p}>
            <Scrub value={r[i]} min={0} max={100} px={5} label={`The rank modulo ${p}`} on={(v) => set({ r: r.map((w, j) => (i === j ? v : w)), real })} /> modulo {p}
            {i < 2 ? ", " : ". "}
          </span>
        ))}
        Can it be <Scrub value={real} min={0} max={100} px={5} label="The rank over the real numbers" on={(v) => set({ r, real: v })} /> over ℝ?
      </p>
      <Choose names={TOLD.map((x) => x.name)} at={TOLD.findIndex((x) => `${x.r} ${x.real}` === `${r} ${real}`)} on={(i) => set(TOLD[i])} label="Ranks to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{ok ? "Yes." : "No."}</p>
        <p>
          {ok
            ? `Put on the diagonal ${and(parts.map(([times, v]) => (`${times === 1 ? "once" : times === 2 ? "twice" : `${times} times`} ${v}`)))}.`
            : `A minor of size ${max} is not 0 modulo ${[2, 3, 5][r.indexOf(max)]}. So it is not 0, and over ℝ the rank is at least ${max}.`}
        </p>
        <p>{ok ? (real === max ? "This is the smallest possible rank." : "None of the numbers below the largest rank is possible, and every other one up to 100 is.") : ""}</p>
      </div>
    </>
  );
}

/** Ranks at the points of the integers: of a small matrix (`small`), or ranks that are only told (`told`). */
export default function OwnRanks({ show = "small" }: { show?: "small" | "told" }) {
  return show === "told" ? <Told /> : <Small />;
}
