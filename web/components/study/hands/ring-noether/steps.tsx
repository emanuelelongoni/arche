"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { divisors, primeCount } from "./ideals";
import "./noether.css";

/** A way down through the ideals of the integers modulo n. */
export default function Steps() {
  const [n, setN] = useState(72);
  const [way, go] = useState([1]);
  const at = way[way.length - 1];
  const next = divisors(n).filter((d) => d > at && d % at === 0);
  const all = primeCount(n);
  const steps = way.length - 1;
  const show = (d: number) => (d === n ? "0" : d === 1 ? "all" : `(${d})`);
  return (
    <>
      <p className="rn-eq">
        Calculate modulo{" "}
        <Scrub
          value={n}
          min={2}
          max={360}
          px={6}
          label="The modulus"
          on={(v) => {
            setN(v);
            go([1]);
          }}
        />
      </p>
      <p className="rn-way">{way.map(show).join(" ⊃ ")}</p>
      <div className="rn-list" role="group" aria-label="The next smaller ideal">
        {next.map((d) => (
          <button key={d} type="button" onClick={() => go([...way, d])}>
            {show(d)}
          </button>
        ))}
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => go([1])}>
          Go down again
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as CSSProperties}>
        <p className="big">
          {steps} step{steps === 1 ? "" : "s"} so far.{" "}
          {at !== n ? "Choose the next smaller ideal." : steps === all ? "Slower is not possible." : "There is a slower way."}
        </p>
        {at === n && <p>
          {n} has {all} prime factor{all === 1 ? "" : "s"}, counted with repetition, and a longest way down has as many steps.
        </p>}
      </div>
    </>
  );
}
