"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, upTo } from "./groups";
import { isPrime, lcm } from "./integers";
import { Chips } from "./parts";

const NUMBERS = upTo(15).map((i) => i + 1);
const PARTS = upTo(11).map((i) => i + 2);

/** Put one number after the other into a subgroup of the integers, unless this would give everything. */
function Whole() {
  const [start, begin] = useState(30);
  const [{ d, refused, last }, put] = useState({ d: 30, refused: [] as number[], last: 0 });
  const again = (v: number) => {
    begin(v);
    put({ d: v, refused: [], last: 0 });
  };
  const take = (k: number) => {
    const next = gcd(d, k);
    put(next === 1 ? { d, refused: [...refused, k], last: k } : { d: next, refused, last: k });
  };
  return (
    <>
      <p>
        Begin with the multiples of <Scrub value={start} min={0} max={60} label="The multiples to begin with" on={again} />, and touch a number to put it in. The rule is that of the text: it goes in, unless this would give the whole group.
      </p>
      <Chips names={NUMBERS.map(String)} look={(i) => ((d ? NUMBERS[i] % d === 0 : false) ? "on" : refused.includes(NUMBERS[i]) ? "none" : undefined)} on={(i) => take(NUMBERS[i])} label="Numbers to put in" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{d === 1 ? "The multiples of 1 are everything." : d === 0 ? "So far there is only 0." : `Now you have the multiples of ${d}.`}</p>
        <p>
          {d === 1
            ? "Begin with a proper subgroup."
            : !last
              ? ""
              : refused.at(-1) === last
                ? `${last} is refused. With ${d} and ${last} together one reaches 1, and so everything.`
                : d === 0 ? "" : last % d === 0 && gcd(d, last) === d ? `${last} is in.` : ""}
        </p>
        <p>{isPrime(d) ? `You stand just before the whole. ${d} is a prime number, and whatever lies outside is refused.` : d > 1 ? `One can still go on. ${upTo(d).slice(2).filter((k) => d % k === 0 && isPrime(k)).join(" or ")} would go in.` : d === 0 ? "Whatever you take first, except 1, goes in." : ""}</p>
      </div>
    </>
  );
}

/** The same with fractions: nothing is ever refused, and one never arrives. */
function Fractions() {
  const [{ n, taken }, put] = useState({ n: 1, taken: 0 });
  return (
    <>
      <p>Begin with the integers, and touch a fraction to put it in.</p>
      <Chips names={PARTS.map((k) => `1/${k}`)} look={(i) => (n % PARTS[i] === 0 ? "on" : undefined)} on={(i) => n % PARTS[i] && put({ n: lcm(n, PARTS[i]), taken: taken + 1 })} label="Fractions to put in" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">Now you have the multiples of {n === 1 ? "1" : `1/${n}`}.</p>
        <p>
          Nothing has to be refused: 1/{2 * n} is still missing. And if you put 1/{2 * n} in, 1/{4 * n} is missing.
        </p>
        <p>{taken > 2 && "So with finitely many fractions you will never stand just before the whole. The text shows that you cannot do it with infinitely many either."}</p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn" disabled={n === 1} onClick={() => put({ n: 1, taken: 0 })}>
          Begin again
        </button>
      </p>
    </>
  );
}

/** Climbing from a subgroup until nothing fits between it and the whole. */
export default function Climb() {
  const [which, choose] = useState(0);
  return (
    <>
      <Choose names={["the integers", "the rational numbers"]} at={which} on={choose} label="Which group" />
      {which ? <Fractions /> : <Whole />}
    </>
  );
}
