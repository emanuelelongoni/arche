"use client";

import { Choose, Scrub, kept } from "../kit";
import { isPrime } from "../ring-factoring/polynomials";
import { Chips, Say, and } from "../ring-shared/parts";
import { avoiding, divisorsOf, hit, type Kind } from "./divisors";

const own = kept<{ m: number; s: number; kind: Kind }>({ m: 60, s: 2, kind: "powers" });
const GIVEN: { name: string; m: number; s: number; kind: Kind }[] = [
  { name: "60, powers of 2", m: 60, s: 2, kind: "powers" },
  { name: "60, powers of 6", m: 60, s: 6, kind: "powers" },
  { name: "12, only 1 and 2", m: 12, s: 2, kind: "two" },
  { name: "8, powers of 2", m: 8, s: 2, kind: "powers" },
];

/** Among the integers: the ideals that contain m, and the largest ones that contain no element of S. */
export default function OwnAvoid() {
  const { m, s, kind } = own.use();
  const { free, largest } = avoiding(m, s, kind);
  const odd = largest.find((d) => !isPrime(d));
  const p = odd ? Array.from({ length: odd }, (_, i) => i).find((x) => x > 1 && odd % x === 0)! : 0;
  const list = and(largest.map((d) => `(${d})`));
  return (
    <>
      <p>
        Among the integers let <i>I</i> = (<Scrub value={m} min={2} max={96} px={8} label="The generator of I" on={(v) => own.set({ m: v })} />), and let <i>S</i> consist of {kind === "powers" ? "all powers" : "the two numbers 1"} {kind === "powers" ? "of" : "and"} <Scrub value={s} min={2} max={12} px={18} label="The number s" on={(v) => own.set({ s: v })} />
        {kind === "powers" ? ", with 1." : "."}
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.m === m && x.s === s && x.kind === kind)} on={(i) => own.set({ m: GIVEN[i].m, s: GIVEN[i].s, kind: GIVEN[i].kind })} label="An example" />
      <Chips of={divisorsOf(m)} label="The ideals that contain I" say={(d) => `(${d})`} shade={(d) => (largest.includes(d) ? "yes" : free.includes(d) ? undefined : "warm")} />
      <p>These are all ideals that contain I. An orange one contains an element of S. A dark one contains none, and every larger one does.</p>
      <Say high="9em">
        <p className="big">{!free.length ? "Every one of them contains an element of S." : odd ? `(${odd}) cannot be enlarged, and it is not prime.` : largest.length > 1 ? `${list} cannot be enlarged. ${largest.length > 2 ? "All" : "Both"} are prime.` : `${list} cannot be enlarged. It is prime.`}</p>
        <p>
          {!free.length
            ? `Already I = (${m}) contains ${hit(m, s, kind)}. So the theorem does not speak of this case.`
            : odd
              ? `${p} · ${odd / p} is in (${odd}), and ${p === odd / p ? `${p} is not` : `neither ${p} nor ${odd / p} is`}. The theorem does not apply: S contains ${s} and not ${s} · ${s} = ${s * s}.`
              : largest.map((d) => `${d} is a prime number and divides ${kind === "powers" ? `no power of ${s}` : `neither 1 nor ${s}`}`).join(", and ") + "."}
        </p>
        {!odd && kind === "two" && free.length > 0 && <p>Here S does not contain {s} · {s}, so the theorem promises nothing. It has gone well by chance.</p>}
      </Say>
      <p className="ringacts">
        <button type="button" onClick={() => own.set({ kind: kind === "powers" ? "two" : "powers" })}>
          {kind === "powers" ? `Leave only 1 and ${s} in S` : `Put all powers of ${s} into S`}
        </button>
      </p>
    </>
  );
}
