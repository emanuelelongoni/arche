"use client";

import { Scrub, kept } from "../kit";
import { Choose, Say, Up, and } from "../ring-shared/parts";
import { Heights } from "./heights";
import { divide, edge, factor, inBrackets, text } from "./polynomials";

type H = (number | null)[];
const own = kept<{ h: H }>({ h: [2, null, null, 0] });
const GIVEN: { name: string; h: H }[] = [
  { name: "X³ + 4", h: [2, null, null, 0] },
  { name: "X⁴ + 4", h: [2, null, null, null, 0] },
  { name: "Eisenstein", h: [1, 2, 1, 3, null, 0] },
  { name: "a point below", h: [1, 0, 0] },
];

/** The reader pulls the heights of the coefficients, and the straight line says which degrees a factor may have. */
export default function OwnEdge() {
  const { h } = own.use();
  const n = h.length - 1;
  const { below, whole } = edge(h);
  const f = h.map((v) => (v === null ? 0 : 2 ** v));
  const size = (to: number) => own.set({ h: Array.from({ length: to + 1 }, (_, i) => (i === to ? h[n] : i === 0 ? h[0] : i < n ? h[i] : null)) });
  const g = n <= 5 && !below.length ? factor(f) : null;
  const between = whole.filter((k) => k > 0 && k < n);
  return (
    <Up>
      <p>
        The heights of a polynomial of degree <Scrub value={n} min={1} max={7} px={26} label="The degree" on={size} />. Pull the points up and down. For <i>p</i> = 2 one such polynomial is {text(f)}.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.h.join() === h.join())} on={(i) => own.set({ h: GIVEN[i].h })} label="Heights to begin with" />
      <Heights h={h} on={(i, to) => own.set({ h: h.map((v, k) => (k === i ? to : v)) })} />
      <Say high="8em">
        {below.length > 0 ? (
          <>
            <p className="big">
              Over {and(below)} a point lies below the line. So it says nothing.
            </p>
            <p>{n <= 5 ? (factor(f) ? `This polynomial is a product: ${text(f)} = ${inBrackets(factor(f)!)} · ${inBrackets(divide(f, factor(f)!)!)}.` : `The polynomial ${text(f)} is irreducible all the same, but this line does not show it.`) : "The factors may have other degrees than the line allows."}</p>
          </>
        ) : between.length === 0 ? (
          <>
            <p className="big">Every polynomial with these heights is irreducible.</p>
            <p>{n === 1 ? "Of degree 1 every polynomial is." : `The line meets no whole point between its ends. It ${h[0]! > h[n]! ? "falls" : "rises"} by ${Math.abs(h[0]! - h[n]!)} on ${n} steps, and these two numbers have no common divisor greater than 1.`} This holds for every prime number in the place of 2, and over the rational numbers.</p>
          </>
        ) : (
          <>
            <p className="big">
              The line leaves room for a factor of degree {between.length > 1 ? `${between.slice(0, -1).join(", ")} or ${between.at(-1)}` : between[0]}.
            </p>
            <p>
              {n > 5 ? "Whether there is one cannot be seen from the heights." : g ? `Here there is one: ${text(f)} = ${inBrackets(g)} · ${inBrackets(divide(f, g)!)}.` : `But ${text(f)} has none. It is irreducible.`}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
