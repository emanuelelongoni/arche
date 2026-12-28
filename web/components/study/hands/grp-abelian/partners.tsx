"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { exponent, inverse, meeting, order, powers, units } from "./abelian";
import "./grp-abelian.css";

/** The moduli whose tables are not too wide. */
const MODULI = Array.from({ length: 93 }, (_, i) => i + 5).filter((n) => units(n).length > 2 && exponent(n) <= 12);

/** The products of the powers of u and of x modulo n, and the change of x that lets each appear once. */
export default function Partners() {
  const [{ n, u, x }, set] = useState({ n: 16, u: 3, x: 5 });
  const all = units(n);
  const [us, xs] = [powers(u, n), powers(x, n)];
  const { d, k, at, roots } = meeting(u, x, n);
  const often = xs.length / d;
  const reached = us.length * d;
  const inside = d === 1;
  const put = (m: number) => {
    const o = units(m);
    const near = (v: number) => o.reduce((p, q) => (Math.abs(q - v) < Math.abs(p - v) ? q : p), o[1]);
    set({ n: m, u: near(u), x: near(x) });
  };
  const pick = (label: string, v: number, on: (v: number) => void) => <Scrub value={all.indexOf(v)} min={0} max={all.length - 1} px={14} label={label} show={(i) => String(all[i])} on={(i) => on(all[i])} />;
  const better = roots.map((w) => (inverse(w, n) * x) % n);
  const pow = (b: string, e: number) => (
    <>
      <i>{b}</i>
      {e > 1 && <sup>{e}</sup>}
    </>
  );
  return (
    <>
      <p>
        Modulo <Scrub value={MODULI.indexOf(n)} min={0} max={MODULI.length - 1} px={9} label="The modulus" show={(i) => String(MODULI[i])} on={(i) => put(MODULI[i])} /> take <i>u</i> = {pick("The element u", u, (v) => set({ n, u: v, x }))} and <i>x</i> = {pick("The element x", x, (v) => set({ n, u, x: v }))}.
      </p>
      <div className="duo">
        <div className="ab-grid" style={{ "--n": us.length } as CSSProperties} role="img" aria-label={`Products of the ${us.length} powers of u with the ${xs.length} powers of x. Each product appears ${often === 1 ? "once" : `${often} times`}.`}>
          {xs.map((y, j) =>
            us.map((v, i) => (
              <span key={`${i},${j}`} data-in={j === 0 ? "u" : j >= d ? (j === d && i === 0 ? "meet" : "again") : undefined}>
                {(v * y) % n}
              </span>
            )),
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p className="big">Each product appears {often === 1 ? "once" : often === 2 ? "twice" : `${often} times`}.</p>
          {inside ? (
            <p>
              {x === u ? <><i>x</i> is <i>u</i> itself.</> : <><i>x</i> is itself a power of <i>u</i>.</>} {us.length === all.length ? "And here the powers of u are all remainders, so there is nothing to look for." : "Take an x that is none."}
            </p>
          ) : (
            <>
              <p>
                The top row holds the powers of <i>u</i>. The first power of <i>x</i> that lies in it is {pow("x", d)} = {at}
                {at !== 1 && <> = {pow("u", k)}</>}.{" "}
                {often === 1 && (reached === all.length ? <>So the powers of <i>x</i> are a partner.</> : `The products are only ${reached} of the ${all.length} remainders. More factors are needed.`)}
              </p>
              {often > 1 && (
                <>
                  <p>
                    {roots.length ? (
                      <>
                        The equation <i>w</i>
                        <sup>{d}</sup> = {at} has {roots.length === 1 ? "the solution" : "the solutions"} {roots.join(", ")} among the powers of <i>u</i>. Divide <i>x</i> by {roots.length === 1 ? "it" : "one of them"}:
                      </>
                    ) : (
                      <>
                        The equation <i>w</i>
                        <sup>{d}</sup> = {at} has no solution among the powers of <i>u</i>. So whichever power of <i>u</i> we multiply <i>x</i> by, the powers of the product meet those of <i>u</i> outside of 1. The order of <i>u</i> is {us.length}, and the largest order is {exponent(n)}.
                      </>
                    )}
                  </p>
                  {roots.length > 0 && (
                    <div className="hands__acts">
                      <Choose names={better.map((y) => `take ${y}`)} at={-1} on={(i) => set({ n, u, x: better[i] })} label="A better x" />
                    </div>
                  )}
                </>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
