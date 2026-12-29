"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { chance, tally, TYPES } from "./random";
import "./grp-abelian.css";

const NONE = Array<number>(TYPES.length + 1).fill(0);
const PRIMES = [2, 3];

/** Many random square tables, and a bar for each small group that comes out at one prime. */
export default function Throw() {
  const [{ p, k }, table] = useState({ p: 2, k: 10 });
  const [counts, count] = useState(NONE);
  const [compare, setCompare] = useState(false);
  const all = counts.reduce((a, b) => a + b, 0);
  const start = (q: number, m: number) => {
    table({ p: q, k: m });
    count(NONE);
  };
  const names = [...TYPES.map((t) => (t.length ? t.map((e) => `C${p ** e}`).join(" × ") : "trivial")), "larger"];
  const expected = TYPES.map((t) => chance(t, p, k));
  const wanted = [...expected, Math.max(0, 1 - expected.reduce((a, b) => a + b, 0))];
  // The full width is seven tenths of all throws, a little more than any of these groups can expect.
  const long = (share: number) => `${Math.min(100, (share * 100) / 0.7)}%`;
  return (
    <>
      <p>
        Tables with <Scrub value={k} min={1} max={12} px={22} label="Rows and columns" on={(m) => start(p, m)} /> {k === 1 ? "row and column" : "rows and columns"}. We keep the factors whose number of elements is a power of {p}.
      </p>
      <div className="hands__acts">
        <Choose names={PRIMES.map((q) => `powers of ${q}`)} at={PRIMES.indexOf(p)} on={(i) => start(PRIMES[i], k)} label="Prime" />
        {[10, 1000].map((n) => (
          <button key={n} type="button" className="btn" onClick={() => count(tally(p, k, n).map((v, i) => v + counts[i]))}>
            Throw {n} tables
          </button>
        ))}
        <button type="button" className="btn" aria-pressed={compare} onClick={() => setCompare(!compare)}>
          What to expect
        </button>
      </div>
      <div className="ab-tally">
        {names.map((n, i) => (
          <div key={i} role="group" aria-label={`${n}: ${counts[i]}`}>
            <span className="ab-unbroken">
              {i < TYPES.length && TYPES[i].length
                ? TYPES[i].map((e, j) => (
                    <span key={j}>
                      {j > 0 && " × "}
                      <i>C</i>
                      <sub>{p ** e}</sub>
                    </span>
                  ))
                : n}
            </span>
            <span className="ab-track">
              <span className="ab-bar" style={{ width: long(all ? counts[i] / all : 0) }} />
              {compare && <span className="ab-expected" style={{ left: long(wanted[i]) }} />}
            </span>
            <span>{counts[i]}</span>
          </div>
        ))}
      </div>
      <div aria-live="polite">
        <p>
          {all === 0 ? "No table has been thrown yet." : `${all} tables so far.`}
          {compare && " The marks show the probabilities."}
        </p>
      </div>
    </>
  );
}
