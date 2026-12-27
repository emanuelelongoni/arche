"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod, upTo } from "../ring-quotient/integers";
import { idempotents, multiples } from "./idempotents";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 12, e: 4 },
  { n: 20, e: 5 },
  { n: 12, e: 2 },
  { n: 16, e: 1 },
];

/** An element e modulo n: the parts re and r(1 - e) of every r, as a table if e is idempotent. */
export default function OwnE() {
  const [{ n, e }, set] = useState(GIVEN[0]);
  const [r, press] = useState(7);
  const good = idempotents(n);
  const ok = good.includes(e);
  const f = mod(1 - e, n);
  const [one, two] = [multiples(e, n), multiples(f, n)];
  const [across, down, turned] = one.length >= two.length ? [one, two, false] : [two, one, true];
  const at = r % n;
  const [x, y] = [mod(at * e, n), mod(at * f, n)];
  const trivial = one.length === 1 || two.length === 1;
  return (
    <>
      <p>
        Press an <i>e</i> modulo <Scrub value={n} min={2} max={24} label="The modulus" on={(to) => set({ n: to, e: Math.min(e, to - 1) })} />. The dark ones are equal to their own squares.
      </p>
      <Choose names={GIVEN.map((g) => `${g.e} modulo ${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.e === e)} on={(i) => set(GIVEN[i])} label="An element to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 8 } as React.CSSProperties}>
        {upTo(n).map((k) => (
          <button key={k} type="button" aria-label={`e = ${k}`} data-on={good.includes(k) ? "full" : undefined} data-now={k === e || undefined} onClick={() => set({ n, e: k })}>
            {k}
          </button>
        ))}
      </div>
      {ok && !trivial && (
        <>
          <p>
            Each <i>r</i> stands {turned ? "in the row" : "in the column"} of <i>re</i> and {turned ? "in the column" : "in the row"} of <i>r</i>(1 − <i>e</i>). Press one.
          </p>
          <div className="places" style={{ "--n": across.length + 1 } as React.CSSProperties}>
            <span className="places__name">+</span>
            {across.map((a) => (
              <span key={a} className="places__name">
                {a}
              </span>
            ))}
            {down.map((b) => [
              <span key={b} className="places__name">
                {b}
              </span>,
              ...across.map((a) => {
                const k = mod(a + b, n);
                return (
                  <button key={`${a} ${b}`} type="button" aria-label={`r = ${k}`} data-on={k === at ? "full" : undefined} onClick={() => press(k)}>
                    {k}
                  </button>
                );
              }),
            ])}
          </div>
        </>
      )}
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {!ok ? `${e} · ${e} is ${mod(e * e, n)}, not ${e}.` : trivial ? `${e} is equal to its own square, but it splits nothing off.` : `ℤ/${n} is a product of a ring with ${one.length} elements and one with ${two.length}.`}
        </p>
        <p>
          {!ok
            ? `Still r is the sum of re and r(1 − e). But re takes ${one.length} values and r(1 − e) takes ${two.length}, and ${one.length} · ${two.length} = ${one.length * two.length} is more than ${n}. So some pairs of values belong to no r, for example the pair of ${e} and 0.`
            : trivial
              ? `One of the two parts is all of ℤ/${n}, and the other is only 0.${good.length === 2 ? ` Modulo ${n} there are no others.` : ` Modulo ${n} there are others that do more.`}`
              : `${at} = ${x} + ${y}. Squared, it is ${mod(at * at, n)}, and the parts squared are ${mod(x * x, n)} and ${mod(y * y, n)}. In every place there is exactly one number.`}
        </p>
      </div>
    </>
  );
}
