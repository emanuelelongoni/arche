"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { listed } from "../set-maps/words";
import { fromHere, gcd, payable, upTo } from "./counting";
import "./amounts.css";

/** Which amounts can be paid, in rows as long as the first stamp is worth, so that one more stamp leads one row down. */
export default function Stamps() {
  const [{ a, b }, set] = useState({ a: 3, b: 5 });
  const g = gcd(a, b);
  const from = fromHere(a, b);
  const first = from < 0 ? [] : upTo(a).map((i) => from + i);
  const rows = 12;
  return (
    <>
      <p>
        Stamps for <Scrub value={a} min={1} max={12} label="The first stamp" on={(v) => set({ a: v, b })} /> and for <Scrub value={b} min={1} max={12} label="The second stamp" on={(v) => set({ a, b: v })} />. A stamp for {a} more leads one row down.
      </p>
      <div className="duo">
        <svg viewBox="0 0 520 510" className="art amounts" role="img" aria-label={from < 0 ? `Only multiples of ${g} can be paid` : `From ${from} on everything can be paid`}>
          {upTo(rows * a).map((n) => (
            <g key={n} transform={`translate(${260 + ((n % a) - (a - 1) / 2) * 42} ${24 + Math.floor(n / a) * 42})`}>
              <circle r={17} data-paid={payable(n, a, b) || undefined} data-first={first.includes(n) || undefined} />
              <text y={6} data-paid={payable(n, a, b) || undefined}>
                {n}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" style={{ "--say": "15em" } as React.CSSProperties} aria-live="polite">
          <p className="big">{from < 0 ? "There are gaps for ever." : from ? `From ${from} on everything can be paid.` : "Everything can be paid."}</p>
          <p>
            {from < 0
              ? `Both ${a} and ${b} are multiples of ${g}, so whatever you pay is one too. The step "add a stamp for ${a}" is as good as ever. But the cases that it needs to begin with are not there.`
              : `${from ? `And ${from - 1} cannot. ` : ""}The step "add a stamp for ${a}" takes its help from ${a === 1 ? "the number just before" : `${a} numbers before`}. So ${a === 1 ? "one case has" : `${a} cases have`} to be done by hand: ${listed(first)}. In the picture they stand in ${a === 1 ? "the only column" : `${a} different columns`}, and below each of them everything is dark.`}
          </p>
          {from >= 0 && a > b && <p>With "add a stamp for {b}" you would need only {b === 1 ? "one case" : `${b} cases`}.</p>}
        </div>
      </div>
    </>
  );
}
