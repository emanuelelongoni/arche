"use client";

import { Choose, Scrub, kept } from "../kit";
import { count, listed } from "../grp-shared/board";
import { gcd, primeOf } from "./numbers";
import "./pieces.css";
import "./cycles.css";

const GIVEN = [
  { name: "2, 3, 1, 1", n: [2, 1, 1, 0, 0, 0] },
  { name: "4, 4, 2, 1", n: [1, 1, 0, 2, 0, 0] },
  { name: "3, 3", n: [0, 0, 2, 0, 0, 0] },
  { name: "6, 2, 3", n: [0, 1, 1, 0, 0, 1] },
];
const own = kept({ n: GIVEN[1].n, p: 2 });
const PRIMES = [2, 3, 5];

/** The cycles of the reader's own permutation. `sum` reads the sum of the orbits modulo a prime, `large` looks for a large stabiliser. */
export default function OwnCycles({ show = "sum" }: { show?: "sum" | "large" }) {
  const { n, p } = own.use();
  const lengths = n.flatMap((c, i) => Array<number>(c).fill(i + 1));
  const size = lengths.reduce((a, b) => a + b, 0);
  const order = lengths.reduce((a, b) => (a * b) / gcd(a, b), 1);
  const long = lengths.filter((l) => l > 1);
  const common = long.reduce(gcd, 0);
  const prime = primeOf(order);
  const divide = PRIMES.filter((q) => order % q === 0);
  let full = 1;
  while (order % (full * p) === 0) full *= p;
  const odd = lengths.find((l) => l % p !== 0);
  return (
    <>
      <p>{show === "sum" ? "Make a permutation: say how many cycles of each length it shall have. Its powers are the group." : "Your permutation again. Now choose the prime."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n.join() === n.join())} on={(i) => own.set({ n: GIVEN[i].n })} label="Cycles to begin with" />
      <p className="counts">
        {n.map((c, i) => (
          <span key={i}>
            <Scrub value={c} min={0} max={3} px={26} label={`Cycles of length ${i + 1}`} on={(v) => own.set({ n: n.map((x, j) => (j === i ? v : x)) })} /> of length {i + 1}
          </span>
        ))}
      </p>
      <div className="pieces__dots" role="img" aria-label={`Cycles of lengths ${listed(lengths)}`}>
        {lengths.map((l, i) => (
          <i key={i} data-one={l === 1 || undefined}>
            {Array.from({ length: l }, (_, d) => (
              <b key={d} />
            ))}
          </i>
        ))}
      </div>
      {show === "large" && (
        <div style={{ marginTop: 18 }}>
          <Choose names={PRIMES.map((q) => `p = ${q}`)} at={PRIMES.indexOf(p)} on={(i) => own.set({ p: PRIMES[i] })} label="Which prime" />
        </div>
      )}
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em", marginTop: 16 } as React.CSSProperties}>
        {show === "sum" ? (
          <>
            <p className="big">
              {size ? `${size} = ${lengths.join(" + ")}` : "0 = 0"}, and the group has {count(order, "element")}.
            </p>
            {order === 1 ? (
              <p>{size ? "Only the identity acts, so every point is fixed. There is nothing to leave out of the sum." : "There are no points at all, and so no fixed points. Both numbers are 0."}</p>
            ) : prime ? (
              <p>
                {order} is a power of {prime}, so the long orbits together are a multiple of {prime}. {count(n[0], "point")} {n[0] === 1 ? "is" : "are"} fixed, and {size} − {n[0]} = {size - n[0]} is {(size - n[0]) / prime} · {prime}. {size % prime ? `${size} is no multiple of ${prime}, so some point had to be fixed.` : n[0] ? `${size} is a multiple of ${prime}, so one fixed point could not be alone.` : `It reads 0 ≡ 0, and there is no fixed point.`}
              </p>
            ) : (
              <p>
                {order} is not a power of a prime. The long orbits have {common === 1 ? "no common factor" : `the common factor ${common}, by the choice of the lengths and not by the order of the group`}.{" "}
                {listed(divide.map((q) => `modulo ${q} the numbers ${size} and ${n[0]} ${(size - n[0]) % q ? "differ" : "agree, but nothing made sure of it"}`)).replace(/^m/, "M")}.
              </p>
            )}
          </>
        ) : (
          <>
            <p className="big">
              The order is {order}
              {order % p ? `, and ${p} does not divide it.` : `, and the largest power of ${p} in it is ${full}.`}
            </p>
            {order % p !== 0 ? (
              <p>Then the statement asks for a stabiliser whose order is divisible by 1. It says nothing.</p>
            ) : size % p ? (
              <p>
                {p} does not divide {size}. So some orbit has a size without the factor {p}, here {odd}. A point in it has a stabiliser of order {order}/{odd} = {order / odd!}, and {full} divides this. {order / odd! === order ? "It is the whole group." : ""}
              </p>
            ) : (
              <p>
                {p} divides {size}, and the statement is silent. {odd ? `Still there is an orbit of size ${odd}, but one had to look.` : `Indeed ${p} divides the size of every orbit, and no stabiliser has order divisible by ${full}.`}
              </p>
            )}
          </>
        )}
      </div>
    </>
  );
}
