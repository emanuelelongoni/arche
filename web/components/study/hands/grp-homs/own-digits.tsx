"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and } from "../grp-foundations/said";
import { digits, powers } from "./near-one";
import "./own-digits.css";

const PLACES = 10;
const GIVEN = [[3, 19], [3, 4], [2, 5], [5, 51], [2, 3], [3, 8]].map(([p, x]) => ({ p, x }));

/** A number of the reader's own, raised to the power p again and again, with its last digits in base p. */
export default function OwnDigits() {
  const [{ p, x }, put] = useState(GIVEN[0]);
  // For p = 2 and j = 1 the page leaves the question to a problem.
  const spared = p === 2 && x % 4 === 3;
  const all = powers(x, p, p > 5 ? 3 : 4);
  const j = all[0].j;
  const shown = spared ? all.slice(0, 1) : all;
  return (
    <>
      <p>
        The number <Scrub value={x} min={1} max={100} px={8} label="The number" on={(v) => put({ p, x: v })} />, and the prime
      </p>
      <div style={{ display: "flex", flexWrap: "wrap", gap: "0 16px" }}>
        <Choose names={[2, 3, 5, 7]} at={[2, 3, 5, 7].indexOf(p)} on={(i) => put({ p: [2, 3, 5, 7][i], x })} label="The prime" />
        <Choose names={GIVEN.map((g) => `${g.x} for ${g.p}`)} at={GIVEN.findIndex((g) => g.p === p && g.x === x)} on={(i) => put(GIVEN[i])} label="A number to begin with" />
      </div>
      <div className="duo">
        <div className="lastdigits">
          <p className="lab">the last digits, written with powers of {p}</p>
          {shown.map(({ y, k, j: near }) => {
            const d = digits(y, p, PLACES);
            const first = y < BigInt(p) ** BigInt(PLACES) ? d.findIndex((v) => v) : 0;
            return (
              <p key={k} className="lastdigits__row">
                <span>
                  {x}
                  {k > 0 && <sup>{p ** k}</sup>}
                </span>
                {d.map((v, i) => (
                  <b key={i} data-look={near !== null && near > 0 && i >= PLACES - near ? "on" : undefined}>
                    {i < first ? "" : v}
                  </b>
                ))}
              </p>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {j === null ? (
            <>
              <p className="big">1 stays 1.</p>
              <p>The difference from 1 is 0, and every power of {p} divides it.</p>
            </>
          ) : j === 0 ? (
            <>
              <p className="big">{x} is not 1 modulo {p}.</p>
              <p>So {p} does not divide {x} − 1, and the rule says nothing. In each row the last digit is {x % p}.</p>
            </>
          ) : spared ? (
            <>
              <p className="big">Here j = 1.</p>
              <p>
                {x} − 1 is divisible by 2, but not by 4. For p = 2 the rule asks for j ≥ 2, so it says nothing about {x}. The second problem below begins with such a number.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                {x} = 1 + {p}
                {j > 1 && <sup>{j}</sup>} · {(x - 1) / p ** j}, so j = {j}.
              </p>
              <p>
                The numbers in the rows, less 1, are divisible by {p} exactly {and(all.map((r) => r.j!))} times. One more in each row, and never two.
              </p>
              <p>
                So modulo {p}
                <sup>{all.at(-1)!.j}</sup> the last row is 1 and no row above it is: the order of {x} is {p ** (all.length - 1)}.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
