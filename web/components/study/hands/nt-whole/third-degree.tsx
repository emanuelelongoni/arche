"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { and, One } from "../nt-division/parts";
import { cubic, missing } from "./field";
import { Axes, to } from "./parts";
import "./whole.css";

const own = kept({ p: 2, q: 1 });
/** Another example for the search: there a square divides the discriminant. */
const sought = kept({ p: 6, q: 2 });
const GIVEN = [
  { name: "X³ + 2X + 1", p: 2, q: 1 },
  { name: "X³ − 4X + 1", p: -4, q: 1 },
  { name: "X³ − 3X − 1", p: -3, q: -1 },
  { name: "X³ − 3X + 2", p: -3, q: 2 },
];
const SEEK = [
  { name: "X³ + 6X + 2", p: 6, q: 2 },
  { name: "X³ − 3X + 4", p: -3, q: 4 },
  { name: "X³ + 8X + 2", p: 8, q: 2 },
  { name: "X³ − 3X − 1", p: -3, q: -1 },
];
const U = 44;
const term = (v: number, x: string) => (v ? ` ${v < 0 ? "−" : "+"} ${Math.abs(v) === 1 && x ? "" : Math.abs(v)}${x}` : "");
/** The two problems of the page about the third roots of 2 and 10 are left to the reader. */
const theirs = (p: number, q: number) => !p && [2, 10].includes(Math.abs(q));

/** X³ + pX + q with p and q of the reader's own: its three roots, its discriminant, and with `search` the candidates for each prime whose square divides it. */
export default function ThirdDegree({ show = "roots" }: { show?: "roots" | "search" }) {
  const store = show === "search" ? sought : own;
  const given = show === "search" ? SEEK : GIVEN;
  const { p, q } = store.use();
  const { disc, rational, factors, roots } = cubic(p, q);
  const squares = factors.filter((f) => f.e > 1).map((f) => f.p);
  const at = roots.map(([x, y]) => [to(230 + x * U), to(230 - y * U)]);
  const found = squares.map((l) => ({ l, one: missing(l, p, q) }));
  return (
    <>
      <p>
        <One>
          X³ + <Scrub value={p} min={-12} max={12} px={16} label="The coefficient p" on={(p) => store.set({ p })} /> · X + <Scrub value={q} min={-12} max={12} px={16} label="The coefficient q" on={(q) => store.set({ q })} />
        </One>
        , and its three complex roots.
      </p>
      <Choose names={given.map((g) => g.name)} at={given.findIndex((g) => g.p === p && g.q === q)} on={(i) => store.set({ p: given[i].p, q: given[i].q })} label="A polynomial to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The three roots of X³${term(p, "X")}${term(q, "")} in the complex plane`}>
          <Axes />
          {[-4, -2, 2, 4].map((k) => (
            <g key={k}>
              <path className="axis" d={`M${230 + k * U} 225v10`} />
              <text x={230 + k * U} y={256}>
                {signed(k)}
              </text>
            </g>
          ))}
          {[[0, 1], [0, 2], [1, 2]].map(([i, j]) => (
            <path key={`${i}${j}`} className="nt-side" d={`M${at[i].join(" ")}L${at[j].join(" ")}`} />
          ))}
          {at.map(([x, y], i) => (
            <circle key={i} cx={x} cy={y} r={9} className="dot-a" />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "search" ? "18em" : "16em" } as React.CSSProperties}>
          <p className="big">
            {show === "search" && squares.length ? `Suspected: ${squares.length === 1 ? "the prime" : "the primes"} ` : null}
            {show === "search" && squares.length ? and(squares) : `The discriminant is ${signed(disc)}`}.
          </p>
          <p>
            {show === "search" && squares.length > 0 && `The discriminant is ${signed(disc)}. `}
            {!disc
              ? "At least two roots are equal, so a difference is 0."
              : (
                <>
                  {factors.length === 1 && factors[0].e === 1 ? `${disc < 0 ? "Up to the sign it" : "It"} is a prime number.` : factors.length ? (
                    <>
                      {disc < 0 ? "Up to the sign it" : "It"} is{" "}
                      {factors.map((f, i) => (
                        <span key={f.p}>
                          {i > 0 && " · "}
                          {f.p}
                          {f.e > 1 && <sup>{f.e}</sup>}
                        </span>
                      ))}
                      .
                    </>
                  ) : null}{" "}
                  {show === "roots" && (disc > 0 ? "All three roots are real." : "One root is real, and the two others are mirror images.")}
                </>
              )}
          </p>
          <p>
            {rational.length ? (
              <>The integer {signed(rational[0])} is a root. So the polynomial is a product, and its roots do not generate a field of degree 3.</>
            ) : !squares.length ? (
              "No square of a prime divides it. So 1, θ, θ² is an integral basis, and nothing is missing."
            ) : show === "roots" ? (
              <>It is divisible by the square of {and(squares)}. So this test does not decide whether a whole number is missing.</>
            ) : theirs(p, q) ? (
              "These candidates are yours. You find them in the problems below."
            ) : (
              found.map(({ l, one }) => (
                <span key={l} style={{ display: "block" }}>
                  {one ? (
                    <>
                      With the denominator {l} a whole number was missing: (<Combination of={one} />) ⁄ {l}.
                    </>
                  ) : (
                    `Of the ${l ** 3 - 1} candidates with the denominator ${l} none is whole.`
                  )}
                </span>
              ))
            )}
          </p>
          {show === "search" && !rational.length && squares.length > 0 && !theirs(p, q) && found.every((f) => !f.one) && <p>So 1, θ, θ² is an integral basis after all. The square was only a suspicion.</p>}
        </div>
      </div>
    </>
  );
}
function Combination({ of }: { of: number[] }) {
  return (
    <>
      {of
        .map((v, i) => ({ v, i }))
        .filter((t) => t.v)
        .map(({ v, i }, k) => (
          <span key={i}>
            {k > 0 && " + "}
            {(v !== 1 || !i) && v}
            {i > 0 && "θ"}
            {i > 1 && "²"}
          </span>
        ))}
    </>
  );
}
