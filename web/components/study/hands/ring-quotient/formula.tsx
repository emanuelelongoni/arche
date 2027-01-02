"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { FOUR, minus, mod, poly, upTo, valueAt, valueInFour } from "./integers";
import "./cells.css";

const GIVEN = [
  { n: 2, c: [0, 1, 1, 0] },
  { n: 3, c: [0, 2, 0, 1] },
  { n: 4, c: [0, 2, 2, 0] },
  { n: 6, c: [1, 0, 1, 0] },
];

/** A polynomial modulo n that the reader makes, and its values at every element. Can all be 0 while it is not 0? */
export default function Formula() {
  const [{ n, c }, set] = useState(GIVEN[3]);
  const values = upTo(n).map((x) => valueAt(c, x, n));
  const zero = values.every((v) => v === 0);
  const nothing = c.every((k) => k === 0);
  const coefficient = (i: number) => <Scrub key={i} value={c[i]} min={0} max={n - 1} label={i ? `Coefficient of X to the ${i}` : "Constant coefficient"} on={(v) => set({ n, c: c.map((k, j) => (j === i ? v : k)) })} />;
  const four = upTo(4).map((x) => valueInFour(c, x));
  const at = four.findIndex((v) => v !== 0);
  const top = c.findLastIndex((k) => k !== 0);
  return (
    <>
      <p className="big">
        {coefficient(3)} <i>X</i>³ + {coefficient(2)} <i>X</i>² + {coefficient(1)} <i>X</i> + {coefficient(0)} modulo <Scrub value={n} min={2} max={6} px={26} label="The modulus" on={(v) => set({ n: v, c: c.map((k) => mod(k, v)) })} />
      </p>
      <p>Look for one that is not 0 and still has the value 0 everywhere. Or begin with one of these.</p>
      <Choose names={GIVEN.map((g) => `${poly(g.c)}, mod ${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.c.join() === c.join())} on={(i) => set(GIVEN[i])} label="A polynomial to begin with" />
      <div className="places" style={{ "--n": n + 1, gridTemplateColumns: `4.6em repeat(${n}, minmax(0, 1fr))` } as React.CSSProperties}>
        <span className="places__name">at</span>
        {upTo(n).map((x) => (
          <span key={x} className="places__name">
            {x}
          </span>
        ))}
        <span className="places__name">value</span>
        {values.map((v, x) => (
          <span key={x} data-on={v ? "part" : "full"}>
            {v}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{nothing ? "This is the polynomial 0." : zero ? "Its value is 0 everywhere, and it is not 0." : "One of its values is not 0. So it is not 0, and one can see it."}</p>
        <p>
          {nothing
            ? "All its coefficients are 0, and so are its values, in every ring."
            : zero
              ? `The coefficient of ${top > 1 ? `X${"⁰¹²³"[top]}` : "X"} is ${c[top]}. ${n === 2 ? `In the field with four elements its value at ${FOUR[at]} is ${FOUR[four[at]]}.` : `In a larger ring it can show itself: in the ring of polynomials modulo ${n}, put in X itself, and the value is ${poly(c)}.`}`
              : `At ${values.findIndex((v) => v)} the value is ${values.find((v) => v)}.`}
        </p>
      </div>
    </>
  );
}

const MODULI = upTo(12).map((k) => k + 2);
/** X² + bX + c modulo 2, 3, … , 13: one modulus without a root shows that there is no integer root. */
export function Modulo() {
  const [{ b, c }, set] = useState({ b: 1, c: -4 });
  const roots = MODULI.map((n) => upTo(n).filter((x) => valueAt([c, b, 1], x, n) === 0));
  const none = roots.findIndex((r) => !r.length);
  const D = b * b - 4 * c;
  const w = Math.sqrt(D);
  const whole = Number.isInteger(w) ? [...new Set([(-b - w) / 2, (-b + w) / 2])] : [];
  const only = roots.filter((r) => !r.length).length;
  return (
    <>
      <p className="big">
        Has <i>X</i>² + <Scrub value={b} min={-9} max={9} label="Coefficient of X" on={(v) => set({ b: v, c })} /> <i>X</i> + <Scrub value={c} min={-20} max={20} px={8} label="Constant coefficient" on={(v) => set({ b, c: v })} /> an integer root?
      </p>
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {MODULI.map((n, i) => (
          <span key={n} data-on={roots[i].length ? undefined : "full"} style={{ alignContent: "center", minHeight: 74 }}>
            <small style={{ fontSize: 14, opacity: 0.75 }}>mod {n}</small>
            {roots[i].length > 3 ? `${roots[i].slice(0, 2).join(", ")}, …` : roots[i].join(", ") || "none"}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">{none >= 0 ? `No. Modulo ${MODULI[none]} there is no root.` : whole.length ? `Yes: ${whole.map(minus).join(" and ")}.` : "No, but these moduli do not show it."}</p>
        <p>
          {none >= 0
            ? `${MODULI[none] > 2 ? `Modulo ${none > 1 ? "the smaller numbers" : "2"} there is one, and that decides nothing. ` : ""}An integer root would be a root for every modulus. ${only > 1 ? `${only} of the twelve say no, and one is enough.` : "Of the twelve only this one says no."}`
            : whole.length
              ? "So there is a root for every modulus, and none of them can say no."
              : "There is a root for each modulus up to 13, and still no integer root."}
        </p>
      </div>
    </>
  );
}
