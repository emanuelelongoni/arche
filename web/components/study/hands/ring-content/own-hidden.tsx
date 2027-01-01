"use client";

import { Fragment } from "react";
import { Scrub, kept } from "../kit";
import { Coefficients } from "../ring-factoring/coefficients";
import { inBrackets, text, times } from "../ring-factoring/polynomials";
import { Chips, Choose, Say, Up, and, raised } from "../ring-shared/parts";
import { content, ratio } from "./products";

/** The given factor f : n, and the reader's h, counted in halves. */
const own = kept({ n: 6, f: [2, 3], h: [12, 6, 12] });
const GIVEN = [
  { name: "from the text", n: 6, f: [2, 3], h: [12, 6, 12] },
  { name: "all divisible by 6", n: 6, f: [2, 3], h: [12, -24, 12] },
  { name: "(3X + 6)⁄12", n: 12, f: [6, 3], h: [8, 16, 8] },
  { name: "2X + 4, not primitive", n: 1, f: [4, 2], h: [1, 1, 3] },
];
const power = (i: number) => (i ? `X${i > 1 ? raised(i) : ""}` : "the constant term");

/** The reader pulls a polynomial h, and sees when its product with a given factor has whole coefficients. */
export default function OwnHidden() {
  const { n, f, h } = own.use();
  const g = content(f);
  const all = times(f, h);
  const bad = all.flatMap((c, i) => (c % (2 * n) ? [i] : [])).reverse();
  const whole = h.every((c) => (c * g) % (2 * n) === 0);
  const k = h.map((c) => (c * g) / (2 * n));
  const step = ratio(n, g);
  return (
    <Up>
      <p>
        Your own <i>h</i> ={" "}
        {[2, 1, 0].map((i) => (
          <Fragment key={i}>
            {i < 2 && " "}
            <span style={{ whiteSpace: "nowrap" }}>
              {i < 2 && "+ "}
              <Scrub value={h[i]} min={-48} max={48} px={9} label={i ? `Coefficient of h at X to the power ${i}` : "Constant term of h"} show={(v) => ratio(v, 2)} on={(v) => own.set({ h: h.map((x, j) => (j === i ? v : x)) })} />
              {i > 0 && <i> X{i > 1 && "²"}</i>}
            </span>
          </Fragment>
        ))}
        , and the given factor (<Coefficients f={f} min={1} max={9} px={16} lead on={(to) => own.set({ f: to })} />) : <Scrub value={n} min={1} max={12} px={16} label="The denominator" on={(v) => own.set({ n: v })} />.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.n === n && x.f.join() === f.join() && x.h.join() === h.join())} on={(i) => own.set({ n: GIVEN[i].n, f: GIVEN[i].f, h: GIVEN[i].h })} label="An example" />
      <Chips of={[...all].reverse()} label="The coefficients of the product, the highest power first" say={(c) => ratio(c, 2 * n)} shade={(c) => (c % (2 * n) ? "warm" : "yes")} />
      <Say high="8em">
        <p className="big">{bad.length ? `The product is not whole at ${and(bad.map(power))}.` : h.some(Boolean) ? `The product is whole, and h = ${step === "1" ? "" : `${step} · `}${inBrackets(k)}.` : "h is 0, and so is the product."}</p>
        <p>
          The given factor is {ratio(g, n)} · ({text(f.map((c) => c / g))}), and the bracket is primitive. So the product is whole exactly if {step === "1" ? "h has whole coefficients" : `every coefficient of h is ${step} times a whole number`}.{" "}
          {!whole && `For ${and(h.flatMap((c, i) => ((c * g) % (2 * n) ? [ratio(c, 2)] : [])))} this is not so.`}
          {g % n === 0 && g > n && " So here h may have fractions: the factor is not primitive, and the theorem does not speak of it."}
        </p>
      </Say>
    </Up>
  );
}
