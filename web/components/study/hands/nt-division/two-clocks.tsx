"use client";

import { Choose, Scrub, kept } from "../kit";
import { gcd, mod, upTo } from "./whole";
import "./division.css";

const own = kept({ m: 4, n: 7, a: 1, b: 3 });
const GIVEN = [
  { name: "4 and 7", m: 4, n: 7 },
  { name: "3 and 5", m: 3, n: 5 },
  { name: "4 and 6", m: 4, n: 6 },
  { name: "5 and 5", m: 5, n: 5 },
];

/** Two moduli of the reader's own: each place of the table is a pair of remainders, and holds the numbers that have them. */
export default function TwoClocks() {
  const { m, n, a, b } = own.use();
  const d = gcd(m, n);
  const all = (m * n) / d;
  const put = (m: number, n: number) => own.set({ m, n, a: Math.min(a, m - 1), b: Math.min(b, n - 1) });
  const find = (p: number, q: number) => upTo(all).find((x) => x % m === p && x % n === q);
  const x = find(a, b);
  return (
    <>
      <p>
        Counted by <Scrub value={m} min={1} max={7} px={26} label="The first modulus" on={(v) => put(v, n)} /> and by <Scrub value={n} min={1} max={7} px={26} label="The second modulus" on={(v) => put(m, v)} />. Touch a place, and you have asked for two remainders.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m && g.n === n)} on={(i) => put(GIVEN[i].m, GIVEN[i].n)} label="Two moduli to begin with" />
      <div className="duo">
        <div className="nt-keep" style={{ "--keep": "384px" } as React.CSSProperties}>
          <div className="nt-table" style={{ gridTemplateColumns: `28px repeat(${n}, minmax(0, 46px))` }}>
            <b />
            {upTo(n).map((q) => (
              <b key={q}>{q}</b>
            ))}
            {upTo(m).flatMap((p) => [
              <b key={`r${p}`}>{p}</b>,
              ...upTo(n).map((q) => {
                const v = find(p, q);
                return (
                  <button key={`${p} ${q}`} type="button" data-on={v === undefined ? "none" : undefined} aria-pressed={p === a && q === b} aria-label={`Remainders ${p} and ${q}: ${v ?? "no number"}`} onClick={() => own.set({ a: p, b: q })}>
                    {v}
                  </button>
                );
              }),
            ])}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{x === undefined ? `No number leaves ${a} and ${b}.` : `${x} leaves ${a} and ${b}, and so does ${x + all}.`}</p>
          <p>
            {d === 1
              ? `${m} and ${n} are coprime. The ${m * n} numbers from 0 to ${m * n - 1} fill the ${m * n} places, one each. The other solutions differ from ${x} by multiples of ${m * n}.`
              : x === undefined
                ? `Both ${m} and ${n} are multiples of ${d}. So the first remainder says that the number is ${a % d} modulo ${d}, and the second says that it is ${mod(b, d)}.`
                : `Both remainders say that the number is ${a % d} modulo ${d}, so they do not contradict each other. All solutions differ by multiples of ${all}.`}
          </p>
          {d > 1 && (
            <p>
              Only {all} of the {m * n} places are taken: those where the two remainders agree modulo {d}. After {all} the numbers begin again at the first place.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
