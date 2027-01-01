"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { INTEGER, PRIMES, smallest, up } from "./zeros";
import "./zeros.css";

/** For each prime number the smallest finite field in which a system has a solution. */
export default function Primes() {
  const [i, choose] = useState(0);
  const [open, show] = useState(false);
  const all = PRIMES.map((p) => smallest(INTEGER[i].fs, p));
  const none = PRIMES.filter((_, j) => !all[j]);
  return (
    <>
      <Choose names={INTEGER.map((s) => s.name)} at={i} on={(j) => (choose(j), show(false))} label="The system" />
      <p>For which prime numbers <i>p</i> is there a solution in some field of characteristic <i>p</i>? Decide first, then look.</p>
      {open ? (
        <>
          <div className="rz-primes">
            {PRIMES.map((p, j) => <div key={p} data-none={all[j] ? undefined : ""}><b>{p}</b><br />{all[j] ? <>{p}{up(all[j])} elements</> : "none"}</div>)}
          </div>
          <p aria-live="polite">Under each prime number stands the size of the smallest field of this characteristic with a solution. {none.length === PRIMES.length ? "Here there is none for any of them, and there is no complex solution either." : none.length === PRIMES.length - 1 ? `Only for ${PRIMES[all.findIndex(Boolean)]} there is one. There is no complex solution.` : none.length ? `Here ${none.length === 1 ? "one of them has" : `${none.length} of them have`} none.` : "Here every one of them has one."}</p>
        </>
      ) : (
        <button type="button" className="btn" onClick={() => show(true)}>Look</button>
      )}
    </>
  );
}
