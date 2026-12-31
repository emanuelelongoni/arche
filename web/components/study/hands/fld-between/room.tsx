"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import "./between.css";

/** The reader proposes an order for the group and sees which forbidden field it demands. */
export default function Room() {
  const [n, setN] = useState(24);
  let [m, k] = [n, 0];
  while (m % 2 === 0) [m, k] = [m / 2, k + 1];
  const odd = m > 1;
  const two = !odd && k > 1;
  const self = n === 4; // the subgroup of index 2 is trivial, and the forbidden field is E itself
  return (
    <>
      <p>
        Suppose that the group of <i>E</i> over ℝ has <Scrub value={n} min={2} max={60} step={2} label="The order of the group" on={setN} /> elements.
      </p>
      <div className="duo">
        <svg viewBox="0 0 260 216" className="art" role="img" aria-label={odd ? `A dotted field of degree ${m} over the real numbers` : self ? "The field E, dotted, of degree 2 over the complex numbers" : two ? "A dotted field of degree 2 over the complex numbers" : "Only the real and the complex numbers"}>
          <path d={n > 2 ? "M90 186V126M90 100V40" : "M90 186V126"} className="btw__axis" />
          <text x={90} y={206} className="btw__name">ℝ</text>
          <text x={90} y={119} className="btw__name">{n > 2 ? "ℂ" : "ℂ = E"}</text>
          {self && <circle cx={90} cy={27} r={13} className="btw__ghost" />}
          {n > 2 && <text x={90} y={32} className="btw__name">E</text>}
          <text x={70} y={160} className="btw__name">2</text>
          {n > 2 && <text x={66} y={74} className="btw__name">{n / 2}</text>}
          {odd && (
            <>
              <path d="M102 192L186 158M186 130L102 36" className="btw__dash" />
              <circle cx={192} cy={144} r={13} className="btw__ghost" />
              <text x={156} y={194} className="btw__name">{m}</text>
            </>
          )}
          {two && !self && (
            <>
              <path d="M102 108L184 86M184 62L102 30" className="btw__dash" />
              <circle cx={192} cy={74} r={13} className="btw__ghost" />
              <text x={152} y={116} className="btw__name">2</text>
            </>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{odd || two ? "Impossible." : "Possible: E is the field of the complex numbers."}</p>
          <p>
            {n} = {k > 1 ? <>2<sup>{k}</sup></> : 2} · {m}.{" "}
            {odd
              ? <>By Sylow there is a subgroup with {2 ** k} elements. Its field has the degree {m} over ℝ. But real polynomials of odd degree have a real root.</>
              : self
                ? <>The group of <i>E</i> over ℂ has 2 elements. So <i>E</i> itself has the degree 2 over ℂ. But all complex square roots are there already.</>
              : two
                ? <>The group of <i>E</i> over ℂ has {n / 2} elements, so it has a subgroup of index 2. Its field has the degree 2 over ℂ. But all complex square roots are there already.</>
                : <>The group demands no field beyond ℝ and ℂ.</>}
          </p>
        </div>
      </div>
    </>
  );
}
