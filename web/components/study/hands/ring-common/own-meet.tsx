"use client";

import { kept, signed } from "../kit";
import { Coefficients } from "../ring-factoring/coefficients";
import { degree, inBrackets, text } from "../ring-factoring/polynomials";
import { Choose, Say, Up } from "../ring-shared/parts";
import { chain, meet, primesIn, resultant } from "./divisor";

const own = kept({ f: [-1, -1, 0, 1], g: [1, 0, 1] });
const GIVEN = [
  { name: "from the text", f: [-1, -1, 0, 1], g: [1, 0, 1] },
  { name: "a root in common", f: [2, -3, 0, 1], g: [2, 3, 1] },
  { name: "no prime at all", f: [1, 1, 0, 1], g: [1, 0, 1] },
  { name: "three primes", f: [-3, 0, 0, 1], g: [3, -1, 1] },
];

const Pair = ({ names }: { names: number[] }) => {
  const { f, g } = own.use();
  return (
    <Up>
      <p>
        <i>f</i> = <Coefficients f={f} min={-9} max={9} px={14} on={(to) => own.set({ f: to })} /> and <i>g</i> = <Coefficients f={g} min={-9} max={9} px={14} on={(to) => own.set({ g: to })} />
      </p>
      <Choose names={names.map((i) => GIVEN[i].name)} at={names.findIndex((i) => GIVEN[i].f.join() === f.join() && GIVEN[i].g.join() === g.join())} on={(i) => own.set({ f: GIVEN[names[i]].f, g: GIVEN[names[i]].g })} label="Two polynomials to begin with" />
    </Up>
  );
};

function Divisions() {
  const { f, g } = own.use();
  const all = chain(f, g);
  const d = all.at(-1)!;
  const n = degree(d);
  return (
    <Up>
      <Pair names={[0, 1]} />
      <ol className="ringsteps">
        {all.map((r, i) => (
          <li key={i}>
            {text(r)}
            {i > 1 && <small> remainder {i - 1}</small>}
          </li>
        ))}
        <li>
          0<small> remainder {all.length - 1}</small>
        </li>
      </ol>
      <Say high="7em">
        <p className="big">{n ? n > 1 ? `The common roots are the roots of ${text(d)}.` : `The only common root is the root of ${text(d)}.` : "There is no common root, not even in a larger field."}</p>
        <p>
          Each remainder is written up to a rational factor. {n ? `The last one that is not 0 is the greatest common divisor${n === degree(g) ? `. Here it is g, so g divides f` : ""}.` : "The last one that is not 0 is a constant."}
        </p>
      </Say>
    </Up>
  );
}

function Primes() {
  const { f, g } = own.use();
  const rho = resultant(f, g);
  const primes = rho ? primesIn(rho) : [];
  const d = chain(f, g).at(-1)!;
  return (
    <Up>
      <Pair names={[0, 2, 3, 1]} />
      <Say high="13em">
        <p className="big">
          The resultant is {signed(rho)}.{" "}
          {!rho ? "They meet everywhere." : primes.length ? `They meet at ${primes.length > 1 ? "the primes" : "the prime"} ${primes.join(", ")}, and at no other.` : "They meet at no prime."}
        </p>
        {!rho && <p>Both are divisible by {inBrackets(d)}. This remains so modulo every prime number.</p>}
        {rho !== 0 && !primes.length && <p>There are u and v with integer coefficients and uf + vg = {signed(rho)}. So there is no common root in any field at all.</p>}
        {primes.slice(0, 6).map((p) => {
          const { d, zero } = meet(f, g, p);
          return (
            <p key={p}>
              Modulo {p}: {zero !== null ? `${zero} is a root of both.` : `both are divisible by ${text(d)}. This has no root among the remainders, but in a larger field it has.`}
            </p>
          );
        })}
      </Say>
    </Up>
  );
}

/** Two polynomials of the reader's own: repeated division (`divisions`), and the resultant with the primes at which they meet (`primes`). */
export default function OwnMeet({ show = "divisions" }: { show?: "divisions" | "primes" }) {
  return show === "divisions" ? <Divisions /> : <Primes />;
}
