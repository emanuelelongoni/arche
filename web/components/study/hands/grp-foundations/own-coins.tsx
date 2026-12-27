"use client";

import { Scrub, kept } from "../kit";
import { gcd, upTo } from "./groups";
import { lcm, pay } from "./integers";
import { Strip } from "./rows";
import { and } from "./said";

const own = kept({ a: 6, b: 10, c: 0 });
const two = kept({ m: 4, n: 6 });

/** 2 · 6 − 10, from how often each number is taken. */
function sum(times: number[], of: number[]) {
  const parts = times.map((t, i) => ({ t, v: of[i] })).filter((p) => p.t);
  parts.sort((x, y) => Math.sign(y.t) - Math.sign(x.t));
  return parts.map(({ t, v }, i) => `${i ? (t < 0 ? " − " : " + ") : t < 0 ? "−" : ""}${Math.abs(t) === 1 ? "" : `${Math.abs(t)} · `}${v}`).join("");
}

function Coins() {
  const { a, b, c } = own.use();
  const coins = [a, b, c].filter((x) => x);
  const d = [a, b, c].reduce(gcd);
  const pairs = coins.length === 3 ? [[0, 1], [0, 2], [1, 2]].map(([i, j]) => gcd(coins[i], coins[j])) : [];
  return (
    <>
      <p>
        Your country has coins of <Scrub value={a} min={0} max={30} label="The first coin" on={(v) => own.set({ a: v })} />, of <Scrub value={b} min={0} max={30} label="The second coin" on={(v) => own.set({ b: v })} /> and of <Scrub value={c} min={0} max={30} label="The third coin" on={(v) => own.set({ c: v })} /> units. A coin of 0 is no coin.
      </p>
      <Strip name="Which amounts can be paid, if change is given" last={30} numbers look={(k) => (d ? (k % d ? undefined : "on") : k ? undefined : "on")} label={d ? `The multiples of ${d}` : "Only 0"} />
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">{d === 0 ? "Without coins only 0 can be paid." : d === 1 ? "Every amount can be paid." : `Exactly the multiples of ${d} can be paid.`}</p>
        <p>{d === 0 ? "This is a subgroup too: the multiples of 0." : coins.includes(d) ? `There is a coin of ${d}, and each other coin is worth a multiple of it.` : `For ${d} = ${sum(pay([a, b, c]), [a, b, c])}, and every coin is worth a multiple of ${d}.`}</p>
        <p>
          {pairs.length > 0 &&
            !coins.includes(d) &&
            (pairs.every((p) => p > d)
              ? `All three coins are needed. Two of them alone pay only multiples of ${and(pairs)}, whichever two one takes.`
              : `Two of the coins would do: ${[[0, 1], [0, 2], [1, 2]].filter((_, i) => pairs[i] === d).map(([i, j]) => `${coins[i]} and ${coins[j]}`)[0]} pay the same amounts.`)}
        </p>
      </div>
    </>
  );
}

function Two() {
  const { m, n } = two.use();
  const [l, d] = [lcm(m, n), gcd(m, n)];
  const LAST = 24;
  const has = (k: number, of: number) => (of ? k % of === 0 : k === 0);
  const row = (name: string, of: number, soft = false) => <Strip name={name} last={LAST} look={(k) => (has(k, of) ? (soft ? "soft" : "on") : undefined)} label={`${name}: ${upTo(LAST + 1).filter((k) => has(k, of)).join(", ")}`} />;
  return (
    <>
      <p>
        The multiples of <Scrub value={m} min={0} max={24} label="The number m" on={(v) => two.set({ m: v })} /> and the multiples of <Scrub value={n} min={0} max={24} label="The number n" on={(v) => two.set({ n: v })} />, from 0 to {LAST}.
      </p>
      <div className="duo duo--even">
        <div>
          {row(`${m}ℤ`, m)}
          {row(`${n}ℤ`, n)}
          {row(`${m}ℤ ∩ ${n}ℤ, what lies in both`, l, true)}
          {row(`${m}ℤ + ${n}ℤ, the sums`, d, true)}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {`${m}ℤ ∩ ${n}ℤ = ${l}ℤ, and ${m}ℤ + ${n}ℤ = ${d}ℤ.`}
          </p>
          <p>
            {m === n
              ? "The two are the same subgroup, and nothing new comes."
              : l === m || l === n
                ? `${l === m ? `${m}ℤ lies in ${n}ℤ, for ${n} divides ${m}` : `${n}ℤ lies in ${m}ℤ, for ${m} divides ${n}`}. So the two rows below repeat the two above.`
                : `Neither lies in the other. ${l > LAST ? `The first common multiple after 0 is ${l}, beyond the end of the row.` : `The first common multiple after 0 is ${l}.`}`}
          </p>
          <p>{m && n ? `And ${d} = ${sum(pay([m, n, 0]), [m, n, 0])}. ${m === n ? "" : `Note that ${d} · ${l} = ${m} · ${n}.`}` : m || n ? `Every number divides 0. So 0ℤ lies in every other subgroup, and this is why gcd(${Math.max(m, n)}, 0) is ${Math.max(m, n)}.` : "Here the greatest common divisor is 0. This is the largest number, if one orders by divisibility."}</p>
        </div>
      </div>
    </>
  );
}

/** The amounts that own coins can pay (`coins`), or the multiples of two numbers, their intersection and their sums (`two`). */
export default function OwnCoins({ show = "coins" }: { show?: "coins" | "two" }) {
  return show === "coins" ? <Coins /> : <Two />;
}
