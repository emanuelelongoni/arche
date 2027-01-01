"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Say } from "../ring-shared/parts";
import { combine } from "./combine";

const own = kept({ p: 7, a: 10, b: 21 });
const GIVEN = [
  { name: "a prime", p: 7, a: 10, b: 21 },
  { name: "6, 4 and 3", p: 6, a: 4, b: 3 },
  { name: "a product that p does not divide", p: 11, a: 8, b: 9 },
];
const part = (v: number) => (v < 0 ? `(${signed(v)})` : String(v));

/** The proof with whole numbers of the reader's own: from 1 = px + ay to b = pbx + aby. */
export default function OwnCombination() {
  const { p, a, b } = own.use();
  const { d, x, y } = combine(p, a);
  const product = (a * b) % p === 0;
  const split = Array.from({ length: p }, (_, i) => i).find((k) => k > 1 && p % k === 0);
  return (
    <>
      <p>
        Whole numbers of your own: <i>p</i> = <Scrub value={p} min={2} max={30} px={10} label="p" on={(v) => own.set({ p: v })} />, <i>a</i> = <Scrub value={a} min={1} max={40} px={10} label="a" on={(v) => own.set({ a: v })} /> and <i>b</i> = <Scrub value={b} min={1} max={40} px={10} label="b" on={(v) => own.set({ b: v })} />. Is <i>p</i> a divisor of <i>ab</i> = {a * b}? {product ? "Yes." : "No."}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p && g.a === a && g.b === b)} on={(i) => own.set({ p: GIVEN[i].p, a: GIVEN[i].a, b: GIVEN[i].b })} label="Numbers to begin with" />
      <Say high="10.5em">
        <p className="big">
          {a % p === 0 ? "Here p divides a, and nothing is to be shown." : d === 1 ? `1 = ${p} · ${part(x)} + ${a} · ${part(y)}` : `The numbers ${p}x + ${a}y are the multiples of ${d}.`}
        </p>
        {a % p !== 0 && d === 1 && (
          <>
            <p>
              Times {b}: {b} = {p} · {part(b * x)} + {a * b} · {part(y)}.
            </p>
            <p>
              {product
                ? `In both terms there is a factor that ${p} divides. So ${p} divides ${b}.`
                : `${p} does not divide ${a * b}. So it does not divide ${b} either, because every divisor of ${b} divides ${a * b}.`}
              {split ? ` (That ${p} can be split does no harm for this a.)` : ""}
            </p>
          </>
        )}
        {a % p !== 0 && d > 1 && (
          <>
            <p>
              So 1 is not among them. This happens only because {p} can be split: {p} = {d} · {p / d}.
            </p>
            <p>{product && b % p ? `And indeed ${p} divides ${a * b} = ${a} · ${b} and neither factor.` : product ? `Here ${p} divides ${b} all the same, but not for this reason.` : `Try b = ${p / d}. Then ${p} divides ab and neither factor.`}</p>
          </>
        )}
      </Say>
    </>
  );
}
