"use client";

import { useState } from "react";
import { Up, count, list } from "../grp-permutations/draw";
import { LINES, PRIMES, built, common, rooted } from "./orders";
import "./classification.css";

/** A long number in groups of three. */
const spaced = (n: bigint) => String(n).replace(/\B(?=(\d{3})+$)/g, "\u202f");

/** The reader multiplies primes. A line joins p with q if p divides q − 1. */
export default function Primes() {
  const [e, set] = useState<number[]>(() => PRIMES.map((p) => (p === 5 || p === 7 || p === 11 ? 1 : 0)));
  const { n, phi, squares, lines, free } = built(e);
  const at = (p: number) => PRIMES.indexOf(p) + 0.5;
  const inside = PRIMES.filter((_, i) => e[i]);
  const [p, q] = lines[0] ?? [];
  const one = !squares.length && !lines.length;
  return (
    <>
      <p>Press primes to multiply them. A second press takes the square, a third takes the prime away.</p>
      <div className="primes">
        <svg viewBox="0 0 11 110" preserveAspectRatio="none" aria-hidden="true">
          {[...LINES].sort(([a, b], [c, d]) => Number(lines.some((l) => l[0] === a && l[1] === b)) - Number(lines.some((l) => l[0] === c && l[1] === d))).map(([a, b]) => (
            <path key={`${a} ${b}`} className={e[PRIMES.indexOf(a)] && e[PRIMES.indexOf(b)] ? "primes__bad" : undefined} d={`M${at(a)} 108C${at(a)} ${101 - 12.5 * (at(b) - at(a))} ${at(b)} ${101 - 12.5 * (at(b) - at(a))} ${at(b)} 108`} />
          ))}
        </svg>
        <div className="primes__row" role="group" aria-label="The primes up to 31">
          {PRIMES.map((r, i) => (
            <button key={r} type="button" data-e={e[i]} aria-label={`${r}, ${["not taken", "taken once", "taken twice"][e[i]]}`} onClick={() => set(e.map((x, j) => (j === i ? (x + 1) % 3 : x)))}>
              {r}
              {e[i] > 1 && <sup>2</sup>}
            </button>
          ))}
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">
          {n === 1n ? "n = 1" : inside.length === 1 && !squares.length ? `n = ${n}` : `n = ${spaced(n)}`}: {one ? "only one group." : "more than one group."}
        </p>
        {squares.length > 0 ? (
          <p>
            The square of {squares[0]} divides n. So C<sub>{squares[0]}</sub> × C<sub>{spaced(n / BigInt(squares[0]))}</sub> has n elements and is not cyclic.
          </p>
        ) : lines.length ? (
          <p>
            {p} divides {q} − 1. The maps x ↦ {rooted(p, q)}
            <Up>i</Up>x + k modulo {q} are {p * q} in number, and they do not all commute.{n > BigInt(p * q) && ` The product with a cyclic group of ${spaced(n / BigInt(p * q))} elements has n elements.`}
          </p>
        ) : (
          <p>{n === 1n ? "The trivial group." : "Every group with n elements is cyclic."} {free.length ? free.length === 1 ? `Without a line one can still add ${list(free)}.` : `Each of these primes alone can be added next without a line: ${free.join(", ")}. Then look again.` : "None of the other primes in the row can be added without a line."}</p>
        )}
        <p>
          {!one && `In the way ${squares.length + lines.length === 1 ? "is" : "are"} ${[squares.length && count(squares.length, "square"), lines.length && count(lines.length, "line")].filter(Boolean).join(" and ")}. `}
          The greatest common divisor of n and φ(n) is {spaced(common(n, phi))}.
        </p>
      </div>
    </>
  );
}
