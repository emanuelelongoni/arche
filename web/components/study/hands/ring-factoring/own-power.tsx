"use client";

import { Scrub, kept, signed } from "../kit";
import { Choose, Say, Up, raised } from "../ring-shared/parts";
import { reason } from "./polynomials";

const own = kept({ n: 6, a: -4 });
const GIVEN = [
  { n: 6, a: -4 },
  { n: 12, a: -4 },
  { n: 6, a: 8 },
  { n: 9, a: 2 },
];
const name = (n: number, a: number) => `X${n > 1 ? raised(n) : ""}${a ? ` ${a < 0 ? "+" : "−"} ${Math.abs(a)}` : ""}`;

/** An exponent and a number: does Xⁿ − a factor, and for which of the two reasons? */
export default function OwnPower() {
  const { n, a } = own.use();
  const why = reason(n, a);
  const primes = Array.from({ length: n + 1 }, (_, q) => q).filter((q) => q > 1 && n % q === 0 && !Array.from({ length: q }, (_, d) => d).some((d) => d > 1 && q % d === 0));
  const x = (k: number) => `X${k > 1 ? raised(k) : ""}`;
  return (
    <Up>
      <p>
        <i>X</i>ⁿ − <i>a</i> with <i>n</i> = <Scrub value={n} min={1} max={24} px={14} label="The exponent n" on={(v) => own.set({ n: v })} /> and <i>a</i> = <Scrub value={a} min={-330} max={130} px={5} label="The number a" on={(v) => own.set({ a: v })} />, over the rational numbers.
      </p>
      <Choose names={GIVEN.map((g) => name(g.n, g.a))} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => own.set(GIVEN[i])} label="An example" />
      <Say high="8em">
        <p className="big">
          {name(n, a)} {why ? "factors." : "is irreducible."}
        </p>
        {why && "q" in why && (
          <p>
            The first reason: {why.q} divides {n}, and {signed(a)} = {why.b < 0 ? `(${signed(why.b)})` : why.b}
            {raised(why.q)}. So {name(n / why.q, why.b)} is a factor.
          </p>
        )}
        {why && "four" in why && (
          <p>
            The second reason: 4 divides {n}, and {signed(a)} = −4 · {why.four}⁴. The factors are {x(n / 2)} − {2 * why.four}
            {x(n / 4)} + {2 * why.four ** 2} and {x(n / 2)} + {2 * why.four}
            {x(n / 4)} + {2 * why.four ** 2}.
          </p>
        )}
        {!why && (
          <p>
            {n === 1
              ? "Degree 1 cannot be split."
              : `${primes.length > 1 ? `The prime numbers ${primes.join(" and ")} divide` : `Only the prime number ${primes[0]} divides`} ${n}, and ${signed(a)} is no ${primes.map((q) => (q === 2 ? "square" : q === 3 ? "cube" : `${q}th power`)).join(" and no ")}. ${n % 4 ? `4 does not divide ${n}.` : `4 divides ${n}, but ${signed(a)} is not −4b⁴.`} There is no third reason.`}
          </p>
        )}
        {!why && a < 0 && <p>{reason(4, a) ? "Pull n to the next multiple of 4. There it factors." : "The second reason needs a multiple of 4 for n, and a = −4b⁴. Of the whole numbers that you can choose here these are −4, −64 and −324."}</p>}
      </Say>
    </Up>
  );
}
