"use client";

import { useState, type CSSProperties } from "react";
import { Frac, Scrub } from "../kit";
import { root, shared } from "./classes";
import { Clock } from "./parts";

/** The equation (ax - 1)(bx - 1) = 0 on a clock of the reader's choice. */
export default function TwoFractions() {
  const [{ a, b, m }, set] = useState({ a: 2, b: 5, m: 60 });
  const put = (d: Partial<{ a: number; b: number; m: number }>) => set((v) => ({ ...v, ...d }));
  const r = root(a, b, m);
  const common = shared(a, b, m);
  return (
    <div className="duo">
      <Clock m={m} on={(h) => h === r?.x} hand={r?.x} label={r ? `A clock with ${m} hours, and a hand that points to ${r.x}` : `A clock with ${m} hours and no hand`} />
      <div>
        <p className="rm-eq">
          <span>
            (<Scrub value={a} min={2} max={12} label="The first denominator" on={(v) => put({ a: v })} />
            <i>x</i> − 1)
          </span>
          <span>
            (<Scrub value={b} min={2} max={12} label="The second denominator" on={(v) => put({ b: v })} />
            <i>x</i> − 1) = 0
          </span>
          <br />
          <span>
            modulo <Scrub value={m} min={1} max={100} label="The modulus" on={(v) => put({ m: v })} />
          </span>
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          {r ? (
            <>
              <p className="big">x = {r.x} is a solution.</p>
              {r.parts.map(({ q, r: rest, den }) => (
                <p key={q}>
                  Modulo {q} it is {rest}, and this is <Frac n={1} d={den} />: {den} · {rest} = {den * rest}
                  {den * rest === 1 ? "." : `, which is 1 modulo ${q}.`}
                </p>
              ))}
              {m === 1 && <p>Modulo 1 all integers are equal.</p>}
              {r.parts.length === 0 || new Set(r.parts.map((p) => p.den)).size > 1 ? null : r.parts.length > 1 && a !== b ? <p>Here one of the two fractions is enough.</p> : null}
            </>
          ) : (
            <>
              <p className="big">There is no solution.</p>
              <p>
                {common} divides {a}, {b} and {m}. Modulo {common} both brackets are −1, and their product is 1.
              </p>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
