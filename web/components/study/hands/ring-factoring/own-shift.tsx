"use client";

import { Scrub, kept } from "../kit";
import { Choose, Say, Up } from "../ring-shared/parts";
import { Heights } from "./heights";
import { divide, edge, height, inBrackets, isPrime, shift, text } from "./polynomials";

/** 1 + X + … with n terms, moved by t, and looked at with the prime p. */
const own = kept({ n: 5, t: 0, p: 5 });
const GIVEN = [
  { name: "five terms", n: 5, t: 0, p: 5 },
  { name: "moved by 1", n: 5, t: 1, p: 5 },
  { name: "moved by 6", n: 5, t: 6, p: 5 },
  { name: "six terms", n: 6, t: 1, p: 3 },
];
const PRIMES = [2, 3, 5, 7];

/** A sum of powers says nothing until it is moved. */
export default function OwnShift() {
  const { n, t, p } = own.use();
  const f = Array<number>(n).fill(1);
  const g = shift(f, t);
  const h = g.map((c) => height(c, p));
  const zero = h[0] === null;
  const flat = !zero && h[0] === 0;
  const { below, whole } = zero ? { below: [], whole: [] } : edge(h);
  const good = !zero && !below.length && whole.length === 2;
  const a = Array.from({ length: n }, (_, i) => i).find((d) => d > 1 && n % d === 0);
  const inner = a ? Array<number>(a).fill(1) : [];
  return (
    <Up>
      <p>
        The sum 1 + <i>X</i> + ⋯ with <Scrub value={n} min={2} max={8} px={24} label="Number of terms" on={(v) => own.set({ n: v })} /> terms, with <i>X</i> + <Scrub value={t} min={-6} max={6} px={18} label="The number that is added to X" on={(v) => own.set({ t: v })} /> in the place of <i>X</i>, and the prime number{" "}
        <Scrub value={PRIMES.indexOf(p)} min={0} max={3} px={26} label="The prime" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i] })} />.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.n === n && x.t === t && x.p === p)} on={(i) => own.set({ n: GIVEN[i].n, t: GIVEN[i].t, p: GIVEN[i].p })} label="An example" />
      <p>{text(g)}</p>
      {zero ? <p>The constant term is 0, so there is no first point.</p> : <Heights h={h.map((v) => (v === null ? null : Math.min(v, 5)))} />}
      <Say high="7em">
        <p className="big">{good ? "The line meets no whole point. The sum is irreducible." : flat ? "The line begins at the height 0. It says nothing." : zero ? (n === 2 ? "This is X itself." : "This splits off a factor X.") : below.length ? "A point lies below the line. It says nothing." : "The line meets a whole point. It leaves room for a factor."}</p>
        <p>
          {isPrime(n)
            ? good
              ? n === 2
                ? "Of degree 1 every polynomial is irreducible."
                : "It was so all the time. Moving the polynomial has only made it visible."
              : `The sum is irreducible, since ${n} is prime. But with these numbers one does not see it. ${n > 7 || (p === n && t === 1) ? "" : p === n ? "Move by 1." : t === 1 ? `Try the prime ${n}.` : `Try the prime ${n}, and move by 1.`}`
            : `Here no moving and no prime can help: ${text(f)} = ${inBrackets(inner)} · ${inBrackets(divide(f, inner)!)}.`}
        </p>
      </Say>
    </Up>
  );
}
