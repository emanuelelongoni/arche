"use client";

import { Scrub, kept } from "../kit";
import { gcd, hours } from "../ring-cancel/residues";
import { Chips, Choose, Say, Up } from "../ring-shared/parts";
import { inBrackets } from "./polynomials";

const own = kept({ n: 6, e: 4 });
const GIVEN = [6, 30, 12, 9];

/** The idempotent elements modulo n. Each gives a factorisation of X, and most often a trivial one. */
export default function OwnSheets() {
  const { n, e } = own.use();
  const idem = hours(n).filter((x) => (x * x) % n === x);
  const clock = (to: number) => own.set({ n: to, e: hours(to).find((x) => x > 1 && (x * x) % to === x) ?? 1 });
  const f = (n + 1 - e) % n;
  const [one, two] = [inBrackets([f, e]), inBrackets([e, f])];
  // e is 1 modulo k and 0 modulo m.
  const [k, m] = [gcd(f, n), gcd(e, n)];
  const real = e > 1;
  return (
    <Up>
      <p>
        Coefficients modulo <Scrub value={n} min={2} max={60} px={9} label="The modulus" on={clock} />. Choose an element that is equal to its square.
      </p>
      <Choose names={GIVEN.map((g) => `modulo ${g}`)} at={GIVEN.indexOf(n)} on={(i) => clock(GIVEN[i])} label="A modulus to begin with" />
      <Chips of={idem} label="Elements equal to their square" at={idem.indexOf(e)} on={(x) => own.set({ e: x })} />
      <Say high="8.5em">
        <p className="big">
          <i>X</i> = {one} · {two}
        </p>
        <p>
          {real
            ? `Modulo ${k} the factors are X and 1, and modulo ${m} they are 1 and X. So neither is a unit, and X is a product. The two sheets are the remainders modulo ${k} and modulo ${m}.`
            : `With ${e} one gets only 1 · X, and 1 is a unit.`}
        </p>
        {!real && <p>{idem.length > 2 ? "Choose another element." : `And there is no other choice, since ${n} is ${hours(n).some((d) => d > 1 && n % d === 0) ? "a power of a prime number" : "a prime number"}. So X is irreducible.`}</p>}
        {real && idem.length > 4 && <p>There are {idem.length} such elements. Each except 0 and 1 cuts the ring into two parts in another way.</p>}
      </Say>
    </Up>
  );
}
