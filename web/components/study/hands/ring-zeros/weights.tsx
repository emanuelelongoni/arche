"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { monomial, TERMS, up, weights } from "./zeros";
import "./zeros.css";

/** Put x = u + yᵉ. Which power of y does each term bring? */
export default function Weights() {
  const [i, choose] = useState(1);
  const [e, put] = useState(1);
  const { terms } = TERMS[i], w = weights(terms, e), top = Math.max(...w);
  const twice = w.filter((n) => n === top).length;
  return (
    <>
      <Choose names={TERMS.map((t) => t.name)} at={i} on={choose} label="The equation" />
      <p>Put <i>x</i> = <i>u</i> + <i>y</i><sup><Scrub value={e} min={1} max={6} label="The exponent e" on={put} /></sup>. Change the exponent. The bars show the highest power of <i>y</i> that each term brings.</p>
      <div className="rz-bars">
        {terms.map(([a, b], j) => (
          <div key={`${a},${b}`} data-twice={twice > 1 && w[j] === top ? "" : undefined}>
            <i>{monomial(a, b)}</i>
            <span style={{ width: `${Math.max(9, (w[j] / 19) * 100)}%` }}>{w[j]}</span>
          </div>
        ))}
      </div>
      <p className="big" aria-live="polite">{twice > 1 ? `${twice === 2 ? "Two" : "Three"} terms bring y${up(top)}. They may cancel.` : `Only one term brings y${up(top)}. Nothing can cancel it.`}</p>
      <p>For which exponents is the highest power alone? Which exponent is surely large enough?</p>
    </>
  );
}
