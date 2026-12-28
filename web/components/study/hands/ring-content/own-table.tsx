"use client";

import { Scrub, kept, signed } from "../kit";
import { Coefficients } from "../ring-factoring/coefficients";
import { text, times } from "../ring-factoring/polynomials";
import { Choose, Say, Up, raised } from "../ring-shared/parts";
import { highest, isPrime } from "./products";
import "./content.css";

const own = kept({ m: 2, g: [4, 3, 2], h: [1, 5, 6] });
const GIVEN = [
  { name: "two odd coefficients", m: 2, g: [4, 3, 2], h: [1, 5, 6] },
  { name: "modulo 3", m: 3, g: [1, 2, 6], h: [3, 3, 4] },
  { name: "3 divides g", m: 3, g: [6, -3, 3], h: [1, 5, 2] },
  { name: "4 is not prime", m: 4, g: [2, 6, 2], h: [2, 4, 2] },
];
const power = (i: number) => (i ? `X${i > 1 ? raised(i) : ""}` : "1");

/** The table of all products of coefficients of two polynomials, and the one place that a prime number cannot divide. */
export default function OwnTable() {
  const { m, g, h } = own.use();
  const [k, l] = [highest(g, m), highest(h, m)];
  const all = times(g, h);
  const prime = isPrime(m);
  const both = k >= 0 && l >= 0;
  const down = [2, 1, 0];
  const lost = all.every((c) => c % m === 0);
  return (
    <Up>
      <p>
        <i>g</i> = <Coefficients f={g} min={-9} max={9} lead on={(to) => own.set({ g: to })} /> and <i>h</i> = <Coefficients f={h} min={-9} max={9} lead on={(to) => own.set({ h: to })} />. Which coefficients does <Scrub value={m} min={2} max={9} px={22} label="The divisor" on={(v) => own.set({ m: v })} /> divide?
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.m === m && x.g.join() === g.join() && x.h.join() === h.join())} on={(i) => own.set({ m: GIVEN[i].m, g: GIVEN[i].g, h: GIVEN[i].h })} label="An example" />
      <table className="producttable" aria-label={`Products of the coefficients. Dark: not divisible by ${m}`}>
        <thead>
          <tr>
            <th />
            {down.map((j) => (
              <th key={j}>
                {signed(h[j])} · {power(j)}
              </th>
            ))}
          </tr>
        </thead>
        <tbody>
          {down.map((i) => (
            <tr key={i}>
              <th>
                {signed(g[i])} · {power(i)}
              </th>
              {down.map((j) => (
                <td key={j} data-on={(g[i] * h[j]) % m ? "no" : "yes"} data-sum={(both && i + j === k + l) || undefined}>
                  {signed(g[i] * h[j])}
                </td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
      <Say high="8em">
        <p className="big">
          {!both ? `${m} divides every coefficient of ${k < 0 ? "g" : "h"}, so also of gh.` : prime ? `${m} does not divide the coefficient of gh at ${power(k + l)}.` : lost ? `${m} divides all coefficients of gh, but not all of g and not all of h.` : `Here ${m} does not divide all coefficients of gh.`}
        </p>
        <p>
          gh = {text(all)}.{" "}
          {both &&
            (prime
              ? `The coefficient ${signed(all[k + l])} is the sum of the framed numbers. Of them ${m} divides all except ${signed(g[k] * h[l])}.`
              : `But ${m} is not a prime number. It can divide a product without dividing a factor, so the argument says nothing.`)}
        </p>
      </Say>
    </Up>
  );
}
