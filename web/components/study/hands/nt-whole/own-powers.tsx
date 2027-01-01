"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Frac, One } from "../nt-division/parts";
import { clear, isWhole, num, powers, traceNorm } from "./field";
import { Rat } from "./parts";
import "../nt-division/division.css";

const ROOTS = [2, 3, 5, 6, 7, 10, 11, 13, 17];
const own = kept({ a: 3, b: 1, d: 5, c: 2 });
const GIVEN = [
  { name: "a relative of φ", a: 3, b: 1, d: 5, c: 2 },
  { name: "whole, but not near", a: 1, b: 1, d: 13, c: 2 },
  { name: "with a half too much", a: 1, b: 1, d: 3, c: 2 },
  { name: "a third", a: 1, b: 1, d: 10, c: 3 },
];
const NEAR = [1, 2, 3, 4, 6, 9, 14];
/** A real number in few digits; the very large and the very small as a power of ten. */
const Real = ({ v }: { v: number }) => {
  const e = Math.floor(Math.log10(Math.abs(v)));
  if (Math.abs(v) >= 5e-5 && e < 7) return <>{dec(v, e < 4 ? 4 : 1)}</>;
  return (
    <One>
      {dec(v / 10 ** e, e < 0 ? 0 : 3)} · 10<sup>{signed(e)}</sup>
    </One>
  );
};

/** A number (a + b√d) / c of the reader's own: its powers beside those of the other root (`near`), and the coordinates of the powers (`denominators`). */
export default function OwnPowers({ show = "near" }: { show?: "near" | "denominators" }) {
  const { a, b, d, c } = own.use();
  const whole = isWhole(a, b, c, d);
  const { trace, norm } = traceNorm(a, b, c, d);
  const [alpha, other] = [1, -1].map((s) => (a + s * b * Math.sqrt(d)) / c);
  const rows = powers(a, b, c, d, 14);
  const equation = (
    <One>
      <i>α</i>² = {trace.n !== 0n && (trace.n === trace.d ? null : trace.n === -trace.d ? "−" : <Rat v={trace} />)}
      {trace.n !== 0n && <i>α</i>} {trace.n === 0n ? <Rat v={{ n: -norm.n, d: norm.d }} /> : <>{norm.n > 0n ? "−" : "+"} <Rat v={{ n: norm.n < 0n ? -norm.n : norm.n, d: norm.d }} /></>}
    </One>
  );
  const bad = rows.slice(1).find((r) => r.sum.d > 1n);
  const n = clear(a, b, c, d);
  return (
    <>
      <p>
        Your number <i>α</i> ={" "}
        <One>
          ( <Scrub value={a} min={-6} max={6} px={18} label="The rational part" on={(a) => own.set({ a })} /> + <Scrub value={b} min={1} max={4} px={26} label="How many roots" on={(b) => own.set({ b })} /> √
          <Scrub value={ROOTS.indexOf(d)} min={0} max={ROOTS.length - 1} px={24} label="The number under the root" show={(i) => ROOTS[i]} on={(i) => own.set({ d: ROOTS[i] })} /> ) ⁄ <Scrub value={c} min={1} max={5} px={26} label="The denominator" on={(c) => own.set({ c })} />
        </One>
        . It satisfies {equation}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b && g.d === d && g.c === c)} on={(i) => own.set(GIVEN[i])} label="A number to begin with" />
      <div className="duo">
        {show === "near" ? (
          <div className="nt-books" style={{ gridTemplateColumns: "repeat(4, auto)", gap: "1px 10px" }}>
            <span data-head="">k</span>
            <span data-head="">
              α<sup>k</sup>
            </span>
            <span data-head="">other root</span>
            <span data-head="">sum</span>
            {NEAR.flatMap((k) => [
              <span key={`${k}k`}>{k}</span>,
              <span key={`${k}a`}>
                <Real v={alpha ** k} />
              </span>,
              <span key={`${k}b`}>
                <Real v={other ** k} />
              </span>,
              <span key={`${k}s`} data-on={rows[k].sum.d === 1n || undefined}>
                {rows[k].sum.d < 10000n && rows[k].sum.n < 10n ** 9n ? <Rat v={rows[k].sum} /> : <Real v={num(rows[k].sum)} />}
              </span>,
            ])}
          </div>
        ) : (
          <div className="nt-books" style={{ gridTemplateColumns: "repeat(3, auto)" }}>
            <span data-head="">power</span>
            <span data-head="">in coordinates</span>
            <span data-head="">needs</span>
            {rows.slice(2, 9).flatMap((r) => [
              <span key={`${r.k}k`}>
                <i>α</i>
                <sup>{r.k}</sup>
              </span>,
              <span key={`${r.k}x`}>
                <Rat v={r.x} /> {r.y.n < 0n ? "−" : "+"} <Rat v={{ n: r.y.n < 0n ? -r.y.n : r.y.n, d: r.y.d }} />
                <i>α</i>
              </span>,
              <span key={`${r.k}n`} data-on={r.den === 1n || undefined}>
                {String(r.den)}
              </span>,
            ])}
          </div>
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": "15.5em" } as React.CSSProperties}>
          {show === "near" ? (
            whole ? (
              Math.abs(other) < 1 ? (
                <>
                  <p className="big">The powers come near to integers.</p>
                  <p>Your α is whole, so every sum is an integer. The other root is {dec(other, 3)}. It lies between −1 and 1, so its powers tend to 0, and α<sup>k</sup> is almost this sum.</p>
                </>
              ) : (
                <>
                  <p className="big">Every sum is an integer.</p>
                  <p>
                    Your α is whole. But the other root is {dec(other, 3)}, and its powers grow. So the sum does not tell where α<sup>k</sup> lies{Math.abs(alpha) < 1 ? ". Here it is the powers of the other root that come near to integers" : ""}.
                  </p>
                </>
              )
            ) : (
              <>
                <p className="big">Not every sum is an integer.</p>
                <p>
                  Your α is not whole. For <i>k</i> = {bad!.k} the sum is <Rat v={bad!.sum} />. {Math.abs(other) < 1 ? (
                    <>
                      The other root still has small powers. So α<sup>k</sup> comes near to these sums, but they are not all integers.
                    </>
                  ) : (
                    `The other root is ${dec(other, 3)}, and its powers do not tend to 0 either.`
                  )}
                </p>
              </>
            )
          ) : whole ? (
            <>
              <p className="big">No power needs a denominator.</p>
              <p>
                The equation of α has integer coefficients. It replaces α² without dividing, again and again.{c > 1 ? ` That you wrote α with a ${c} below does not matter.` : ""}
              </p>
            </>
          ) : (
            <>
              <p className="big">No denominator is enough for all.</p>
              <p>
                The equation of α has a coefficient that is not an integer, and the denominators grow without end. But {n} · α is whole, and no smaller positive integer does it.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
