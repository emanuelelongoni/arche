"use client";

import { useState } from "react";
import { derivative, parts } from "./layers";
import "./layers.css";

const Term = ({ c, n }: { c: number; n: number }) => (
  <>
    {(c > 1 || n === 0) && c}
    {n > 0 && <i>x</i>}
    {n > 1 && <sup>{n}</sup>}
  </>
);

/** A polynomial from its coefficients, the highest power first, each term in the colour of its exponent modulo 3. */
function Row({ f, shift = 0 }: { f: number[]; shift?: number }) {
  const list = f.map((c, n) => ({ c, n })).filter((t) => t.c).reverse();
  if (!list.length) return <>0</>;
  return list.map(({ c, n }, i) => (
    <span key={n}>
      {i > 0 && " + "}
      <span className={`lay__r${(n + shift) % 3}`}>
        <Term c={c} n={n} />
      </span>
    </span>
  ));
}

/** The reader sets the coefficients of a polynomial modulo 3 and reads its three coordinates off its derivatives. */
export default function Taylor() {
  const [f, setF] = useState([1, 1, 0, 0, 2, 1, 0, 0]);
  const f1 = derivative(f);
  const f2 = derivative(f1);
  const [u, v, w] = parts(f);
  const down = (g: number[], k: number) => g.slice(k);
  return (
    <>
      <p>Tap a coefficient to change it. We calculate modulo 3.</p>
      <div className="lay__cells" role="group" aria-label="The coefficients">
        {f.map((_, j) => {
          const n = f.length - 1 - j;
          return (
            <button key={n} type="button" className={`lay__cell lay__cell--${n % 3}`} aria-label={`The coefficient of x to the power ${n}: ${f[n]}`} onClick={() => setF(f.map((c, i) => (i === n ? (c + 1) % 3 : c)))}>
              <b>{f[n]}</b>
              <span>{n === 0 ? "1" : <><i>x</i>{n > 1 && <sup>{n}</sup>}</>}</span>
            </button>
          );
        })}
      </div>
      <dl className="lay__rows" aria-live="polite">
        <dt><i>f</i></dt>
        <dd><Row f={f} /></dd>
        <dt><i>f</i> ′</dt>
        <dd><Row f={f1} shift={1} /></dd>
        <dt><i>f</i> ″</dt>
        <dd><Row f={f2} shift={2} /></dd>
        <dt><i>w</i> = −<i>f</i> ″</dt>
        <dd><Row f={down(w, 2)} shift={2} /></dd>
        <dt><i>v</i> = <i>f</i> ′ − 2<i>wx</i></dt>
        <dd><Row f={down(v, 1)} shift={1} /></dd>
        <dt><i>u</i> = <i>f</i> − <i>vx</i> − <i>wx</i><sup>2</sup></dt>
        <dd><Row f={u} /></dd>
      </dl>
      <p>
        {[u, v, w].every((g) => g.every((c) => !c))
          ? "Everything is 0."
          : [...v, ...w].every((c) => !c)
            ? "The derivative is 0. So f is a polynomial in x³, and no derivation moves it."
            : "In u, v and w only the powers of x³ occur. Each colour is one of the three coordinates."}
      </p>
    </>
  );
}
