"use client";

import { useState } from "react";
import { gcd } from "../numbers";
import "../grp-solvable/solvable.css";
import "./corners.css";

const TEN = Array.from({ length: 10 }, (_, i) => i + 1);
const LISTS = [
  { name: "Powers of 2", start: 1, step: () => 2, show: (k: number) => String(2 ** k) },
  { name: "Odd products", start: 1, step: (k: number) => 2 * k + 1, show: (k: number) => (k < 4 ? TEN.slice(0, k + 1).map((i) => 2 * i - 1).join("·") : `1·3·…·${2 * k + 1}`) },
  { name: "All products", start: 1, step: (k: number) => k, show: (k: number) => `${k}!` },
];

/** Which of the laws x^k = e of an endless list hold in the cyclic group with n elements. */
export default function Lists() {
  const [n, count] = useState(12);
  const [which, choose] = useState(0);
  const list = LISTS[which];
  // The exponent modulo n is enough, and it is built factor by factor.
  let e = list.start % n;
  const holds = TEN.map((k) => (e = (e * (list.step(k) % n)) % n) === 0);
  const twos = n / gcd(n, 2 ** 6);
  const later = which === 0 ? twos === 1 : which === 1 ? n % 2 === 1 : true;
  let first = 1;
  if (later) for (let f = list.step(1) % n; f % n; f = (f * list.step(first)) % n) first++;
  return (
    <>
      <div className="gs-list" role="group" aria-label="The list">
        {LISTS.map((l, i) => (
          <button key={l.name} type="button" aria-pressed={i === which} onClick={() => choose(i)}>
            {l.name}
          </button>
        ))}
      </div>
      <label className="gs-row">
        <span>{n} elements</span>
        <input type="range" min={1} max={64} value={n} onChange={(ev) => count(+ev.target.value)} />
      </label>
      <ol className="ac-laws">
        {TEN.map((k) => (
          <li key={k} data-on={holds[k - 1] || undefined} aria-label={`x to the power ${list.show(k)} is e: ${holds[k - 1] ? "holds" : "fails"}`}>
            x<sup>{list.show(k)}</sup> = e
          </li>
        ))}
      </ol>
      <div aria-live="polite">
        <p className="big">{later ? (first === 1 ? "All laws of the list hold." : `From law ${first} on all of them hold.`) : "Every law of the list fails."}</p>
        <p>
          This is the cyclic group with {n} element{n === 1 ? "" : "s"}. In it x<sup>k</sup> = e holds exactly if {n} divides k.
        </p>
      </div>
    </>
  );
}
