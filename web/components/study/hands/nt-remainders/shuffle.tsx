"use client";

import { type CSSProperties } from "react";
import { Choose, Scrub, kept } from "../kit";
import { span, sumOf, values } from "./classes";
import { Pow } from "./parts";

/** Each of the two places on the page keeps its own polynomial: the first one shows no fourth power and fewer moduli. */
const stores = { values: kept({ p: 7, f: [2, 1, 4, 3, 0] }), sums: kept({ p: 7, f: [2, 1, 4, 3, 0] }) };
const PRIMES = [5, 7, 11, 13];

/** A polynomial of the reader's own modulo a prime. At first its values, later the sums of their powers. */
export default function Shuffle({ show }: { show: "values" | "sums" }) {
  const own = stores[show];
  const { p, f } = own.use();
  const top = show === "sums" ? 4 : 3;
  const v = values(f, p);
  const twice = v.filter((x, i) => v.indexOf(x) !== i);
  const degree = f.reduce((d, a, i) => (a ? i : d), 0);
  const sums = span(p - 1, 1).map((k) => sumOf(v, k, p));
  const first = sums.findIndex((s, i) => s !== (i === p - 2 ? p - 1 : 0));
  return (
    <>
      <Choose names={PRIMES.slice(0, show === "sums" ? 4 : 2).map((q) => `modulo ${q}`)} at={PRIMES.indexOf(p)} label="The modulus" on={(i) => own.set({ p: PRIMES[i], f: f.map((a) => a % PRIMES[i]) })} />
      <p className="rm-eq rm-wrap">
        {span(top + 1).reverse().map((i) => (
          <span key={i}>
            <Scrub value={f[i]} min={0} max={p - 1} label={i ? `The coefficient of x to the power ${i}` : "The constant term"} on={(a) => own.set({ f: f.map((b, j) => (j === i ? a : b)) })} />
            {i > 0 && <Pow x="x" n={i} />}
            {i > 0 && " + "}
          </span>
        ))}
      </p>
      <div className="rm-row" style={{ "--n": p } as CSSProperties}>
        {span(p).map((x) => (
          <span key={x} className="rm-top">
            {x}
          </span>
        ))}
        {v.map((y, x) => (
          <span key={x} data-kind={twice.includes(y) ? "again" : undefined}>
            {y}
          </span>
        ))}
      </div>
      {show === "values" ? (
        <div className="duo__say" aria-live="polite" style={{ "--say": "4.5em" } as CSSProperties}>
          <p className="big">{twice.length ? `Some value is repeated, for example ${twice[0]}.` : `Every class modulo ${p} is taken once. The remainders are shuffled.`}</p>
          <p>{degree === 3 ? (p === 7 ? "Look for a polynomial of degree 3 for which no value is repeated." : "Modulo 5 some polynomials of degree 3 shuffle, and others do not.") : f.some((a) => a) ? `This polynomial has the degree ${degree}.` : "This is the polynomial 0. It has only the value 0."}</p>
        </div>
      ) : (
        <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as CSSProperties}>
          <p>The sums of the first powers, the squares, the cubes and so on of these values:</p>
          <div className="rm-row" style={{ "--n": Math.max(p - 1, 6) } as CSSProperties}>
            {sums.map((s, i) => (
              <span key={i} data-kind={i === first ? "again" : undefined}>
                {s}
              </span>
            ))}
          </div>
          <p className="big">{first < 0 ? "All sums are those of a shuffle, and every value is taken once." : `The ${["values", "squares", "cubes"][first] ?? `powers with the exponent ${first + 1}`} give ${sums[first]}. For a shuffle it would be ${first === p - 2 ? p - 1 : 0}.`}</p>
          <p>
            {degree >= 2 && (p - 1) % degree === 0
              ? `The degree ${degree} divides ${p - 1}. So the powers with the exponent ${(p - 1) / degree} cannot have the sum 0.`
              : degree < 2
                ? degree
                  ? "The degree is 1. Such a polynomial always shuffles."
                  : "A constant has one value only."
                : `The degree ${degree} does not divide ${p - 1}. The theorem says nothing here.`}
          </p>
        </div>
      )}
    </>
  );
}
