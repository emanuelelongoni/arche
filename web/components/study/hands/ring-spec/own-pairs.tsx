"use client";

import { Scrub, kept } from "../kit";
import { Names, PRIMES, WIDTH, X } from "./line";
import { factors } from "./numbers";

/** The reader's ring: the pairs of integers with the same remainder modulo m. And a pair (a, a + jm) in it. */
const own = kept({ m: 6, a: 0, j: 2 });
const and = (all: (number | string)[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
const minus = (v: number) => (v < 0 ? `−${-v}` : `${v}`);

function Meet({ m, ps }: { m: number; ps: number[] }) {
  if (m === 0)
    return (
      <>
        <p className="big">The two copies are one.</p>
        <p>Equal modulo 0 means equal. So the pairs are the (a, a), a copy of ℤ. And (0, 0) · (0, 0) = (0, 0) says nothing.</p>
      </>
    );
  if (m === 1)
    return (
      <>
        <p className="big">The two copies do not meet.</p>
        <p>Modulo 1 all numbers are equal, so these are all pairs of integers. And (1, 0) · (0, 1) = 0 with (1, 0) + (0, 1) = 1: the space falls into two pieces.</p>
      </>
    );
  return (
    <>
      <p className="big">
        The two copies meet over {and(ps)}.
      </p>
      <p>
        ({m}, 0) · (0, {m}) = 0, and both factors are zero where the copies meet. There only the common remainder of a pair counts.
      </p>
      {factors(m).some(([, e]) => e > 1) && <p>The points know only the prime divisors of {m}. They are the same for {ps.reduce((x, y) => x * y, 1)}.</p>}
    </>
  );
}

function Partner({ m, a, b }: { m: number; a: number; b: number }) {
  const pair = `(${minus(a)}, ${minus(b)})`;
  if (!m)
    return (
      <>
        <p className="big">{a ? "No partner." : "0 has every element as a partner."}</p>
        <p>With m = 0 your ring is a copy of ℤ. There only 0 has partners.</p>
      </>
    );
  if (!a && !b)
    return (
      <>
        <p className="big">Every element other than 0 is a partner of 0.</p>
        <p>It is zero on both copies.</p>
      </>
    );
  if (a && b) {
    const zero = [a, b].map((v) => factors(v).map(([p]) => p));
    return (
      <>
        <p className="big">{pair} has no partner.</p>
        <p>
          {zero[0].length + zero[1].length ? "It is zero at some points, but at the long bar of neither copy." : "It is zero at no point."} A partner would have to be 0 in both entries.
        </p>
      </>
    );
  }
  const other = a ? `(0, ${m})` : `(${m}, 0)`;
  return (
    <>
      <p className="big">
        {pair} · {other} = 0.
      </p>
      <p>
        {pair} is zero on the whole {a ? "lower" : "upper"} copy, the bar included. So it lies in a minimal prime ideal, and {other} is a partner.
      </p>
    </>
  );
}

/** The reader's ring of pairs, twice: how the two copies of ℤ meet (`meet`), and which pairs have a partner (`partner`). */
export default function OwnPairs({ show = "meet" }: { show?: "meet" | "partner" }) {
  const { m, a, j } = own.use();
  const b = a + j * m;
  const ps = m > 1 ? factors(m).map(([p]) => p) : [];
  const partner = show === "partner";
  const joined = (p: number) => m === 0 || m % p === 0;
  const [U, L] = [70, 190];
  const y = (p: number, side: number) => (joined(p) ? (U + L) / 2 : side ? L : U);
  /** Is the pair zero there? */
  const zero = (p: number, side: number) => (side ? b : a) % p === 0;
  const row = (side: number) => `M40 ${m ? (side ? L : U) : 130}${PRIMES.map((p, i) => `L${X(i)} ${y(p, side)}`).join("")}L${WIDTH - 18} ${m ? (side ? L : U) : 130}`;
  return (
    <>
      <p>
        The pairs of integers with equal remainders modulo <Scrub value={m} min={0} max={30} px={12} label="The number m" on={(v) => own.set({ m: v })} />.{" "}
        {partner && (
          <>
            Your pair is ({" "}
            <Scrub value={a} min={-30} max={30} px={10} label="The first entry" on={(v) => own.set({ a: v })} /> , <Scrub value={j} min={-6} max={6} px={18} label="The second entry" show={() => minus(b)} on={(v) => own.set({ j: v })} /> ).
          </>
        )}
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${WIDTH} 280`} className="art art--square" role="img" aria-label={m === 0 ? "One copy of the points of the integers" : ps.length ? `Two copies of the points of the integers that meet at ${and(ps)}` : "Two copies that do not meet"}>
          <path className="rs-bar" d={row(0)} opacity={!partner || (a === 0) ? 1 : 0.35} strokeLinejoin="round" />
          {m > 0 && <path className="rs-bar" d={row(1)} opacity={!partner || (b === 0) ? 1 : 0.35} strokeLinejoin="round" />}
          {PRIMES.map((p, i) =>
            [0, 1].map((side) =>
              joined(p) && side ? null : <circle key={`${p}${side}`} cx={X(i)} cy={y(p, side)} r={joined(p) && m ? 11 : 9} className={partner ? (zero(p, side) ? "rs-on" : "rs-off") : joined(p) && m ? "rs-other" : "rs-on"} />,
            ),
          )}
          <text data-start x={40} y={30}>
            {m ? "the first entry" : "both entries"}
          </text>
          {m > 0 && (
            <text data-start x={40} y={230}>
              the second entry
            </text>
          )}
          <Names y={266} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          {partner && <p className="lab">dark points: there your pair is zero</p>}
          {partner ? <Partner m={m} a={a} b={b} /> : <Meet m={m} ps={ps} />}
          {ps.some((p) => p > 23) && <p>(The point {ps.at(-1)} lies to the right of the picture.)</p>}
        </div>
      </div>
    </>
  );
}
