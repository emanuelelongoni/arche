"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, primeCount } from "./ideals";
import "./noether.css";

const START = [[64], [0]];

/** The reader names missing numbers. After each one the longest possible rest of the game is known. */
export default function Missing() {
  const [at, choose] = useState(0);
  const [lists, set] = useState(START);
  const [n, put] = useState(48);
  const list = lists[at];
  const d = list.reduce(gcd, 0);
  const missing = d ? n % d !== 0 : n !== 0;
  const ideal = at ? (d ? `(X, ${d})` : "(X)") : `(${d})`;
  const change = (l: number[]) => set(lists.map((v, i) => (i === at ? l : v)));
  const bound = d ? primeCount(d) : null;
  return (
    <>
      <Choose names={["integers", "integer polynomials"]} at={at} on={choose} label="Which ring" />
      <p>{at ? "The first name was X. Now only constant terms count, so name numbers." : "The first name was 64. Name numbers that are still missing, and play as long as you can."}</p>
      <div className="rn-list" aria-label="The list so far">
        {list.map((v, i) => (
          <span key={i}>{at && !i ? <i>X</i> : v}</span>
        ))}
      </div>
      <p className="rn-eq">
        Is <Scrub value={n} min={1} max={1024} px={5} label="The next number" on={put} /> missing?
      </p>
      <p className="hands__acts">
        <button type="button" className="btn" disabled={!missing} onClick={() => change([...list, n])}>
          Put it on the list
        </button>
        <button type="button" className="drill__link" onClick={() => change(START[at])}>
          Start again
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as CSSProperties}>
        <p className="big">
          {missing ? `${n} is missing.` : `${n} is there already.`} The list generates {ideal}.
        </p>
        <p>
          {bound === null
            ? "Every number other than 0 is missing still. In the game itself there is no bound yet, because the next number can have as many prime factors as you like. Here the numbers go only up to 1024 = 2¹⁰, so at most 11 more names can follow."
            : bound === 0
              ? "Nothing is missing any more. The game is over."
              : `${d} has ${bound} prime factor${bound > 1 ? "s" : ""}. So at most ${bound} more name${bound > 1 ? "s" : ""} can follow.`}
        </p>
      </div>
    </>
  );
}
