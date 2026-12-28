"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { mod, upTo } from "../nt-division/whole";
import { primes } from "../nt-whole/prime";
import { Coefficient, at, form, why } from "./parts";
import { candidates, fails, free, isSquareMod, symbol } from "./symbol";
import "../nt-division/division.css";
import "./quadratic.css";

const M = 60;
const LIST = primes(199).slice(1);
const own = kept({ a: -7, b: 15, n: 7, q: 71 });
const GIVEN = [
  { name: "−7 and 15", a: -7, b: 15 },
  { name: "both negative", a: -5, b: -6 },
  { name: "one is a square", a: 9, b: -14 },
  { name: "10 and −33", a: 10, b: -33 },
];
const COUNT = ["none", "one", "two", "three", "four", "five", "six", "seven", "eight"];

/** z² = ax² + by² with a and b of the reader's own: where it fails, and why (`board`); and the last place, found from all others (`last`). */
export default function Board({ show = "board" }: { show?: "board" | "last" }) {
  const { a, b, n, q } = own.use();
  if (show === "last") {
    const places = candidates(n, q).filter((v) => v !== q);
    const bad = places.filter((v) => symbol(n, q, v) < 0);
    const ok = bad.length % 2 === 0;
    const r = ok ? upTo(q).find((r) => mod(r * r - n, q) === 0) : undefined;
    const same = n % q === 0;
    return (
      <>
        <p>
          Is <Coefficient value={n} max={30} label="The number" on={(n) => own.set({ n })} /> a square modulo the prime <Scrub value={LIST.indexOf(q)} min={0} max={LIST.length - 1} px={12} label="The prime number" show={(i) => LIST[i]} on={(i) => own.set({ q: LIST[i] })} />? Look at the equation <i>z</i>² = {form(n, q)}, and leave the place {q} for the end.
        </p>
        <div className="duo">
          <div className="nt-list nt-keep" style={{ "--keep": "14em" } as React.CSSProperties}>
            {places.flatMap((v) => {
              const f = symbol(n, q, v) < 0;
              return [
                <span key={v} data-on={f || undefined} data-off={!f || undefined}>
                  {at(v)}
                </span>,
                <span key={`${v}f`} data-on={f || undefined} data-off={!f || undefined}>
                  {f ? "fails" : "no"}
                </span>,
                <span key={`${v}w`} data-on={f || undefined} data-off={!f || undefined}>
                  {why(n, q, v)}
                </span>,
              ];
            })}
            <span>{q}</span>
            <span>?</span>
            <span>the place that we did not look at</span>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
            {same ? (
              <>
                <p className="big">{q} divides your number.</p>
                <p>Then it leaves the remainder 0, the square of 0, and there is nothing to ask. Take another prime.</p>
              </>
            ) : (
              <>
                <p className="big">
                  {signed(n)} is {ok ? "" : "not "}a square modulo {q}.
                </p>
                <p>
                  Among the other places the equation fails at {COUNT[bad.length]}. The number of all failures is even. So it {ok ? "does not fail" : "fails"} at {q}
                  {ok ? "." : " too."}
                </p>
                {r !== undefined && (
                  <p>
                    We only know that there is a root. One has to look for it: {r}² = {signed(n)} {r * r >= n ? "+" : "−"} {Math.abs(r * r - n) / q} · {q}.
                  </p>
                )}
              </>
            )}
          </div>
        </div>
      </>
    );
  }
  const places = candidates(a, b);
  const bad = fails(a, b);
  const cut = [a, b].filter((v) => free(v) !== v);
  return (
    <>
      <p>
        Your equation is <i>z</i>² = <Coefficient value={a} max={M} label="The coefficient a" on={(a) => own.set({ a })} /> · <i>x</i>² + <Coefficient value={b} max={M} label="The coefficient b" on={(b) => own.set({ b })} /> · <i>y</i>².
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="An equation to begin with" />
      <div className="duo">
        <div className="nt-list nt-keep" style={{ "--keep": "17em" } as React.CSSProperties}>
          {places.flatMap((v) => {
            const f = bad.includes(v);
            return [
              <span key={v} data-on={f || undefined} data-off={!f || undefined}>
                {at(v)}
              </span>,
              <span key={`${v}f`} data-on={f || undefined} data-off={!f || undefined}>
                {f ? "fails" : "no"}
              </span>,
              <span key={`${v}w`} data-on={f || undefined} data-off={!f || undefined}>
                {why(a, b, v)}
              </span>,
            ];
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{bad.length ? `It fails at ${COUNT[bad.length]} of the places.` : "It fails nowhere."}</p>
          <p>
            {bad.length === 0
              ? "Change one of the numbers by a little, and see how many places appear at once."
              : bad.length === 2
                ? `They are ${at(bad[0])} and ${at(bad[1])}. Try to get rid of one of them and to keep the other.`
                : "Try to get rid of a single one of them."}
          </p>
          <p>At all places that are not in the list both numbers are units, and it does not fail.</p>
          {cut.length > 0 && <p>Squares do not matter: {cut.map((v) => `${signed(v)} counts as ${signed(free(v))}`).join(", and ")}.</p>}
        </div>
      </div>
    </>
  );
}
