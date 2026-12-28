"use client";

import { Choose, Scrub, kept } from "../kit";
import { Chips, Say } from "../ring-shared/parts";
import { divisors, gcd, hours, oneOf } from "./residues";

/** The multiples of d on the clock with n hours, and the one of them that is tried as a one. */
const own = kept({ n: 12, d: 4, e: 8 });

/** The reader looks for the one of a part of a clock: does e · s give back every multiple s of d? */
export default function OwnOne() {
  const { n, d, e } = own.use();
  const part = hours(n / d).map((k) => k * d);
  const good = part.filter((s) => (e * s) % n === s);
  const bad = part.find((s) => (e * s) % n !== s);
  const is = oneOf(n, d) !== undefined;
  const g = gcd(d, n / d);
  const clock = (to: number) => {
    const step = divisors(to).reduce((a, b) => (Math.abs(b - d) < Math.abs(a - d) ? b : a));
    own.set({ n: to, d: step, e: e < to && e % step === 0 ? e : 0 });
  };
  return (
    <>
      <p>
        The clock with <Scrub value={n} min={1} max={36} label="Hours of the clock" on={clock} /> {n === 1 ? "hour" : "hours"}, and on it the multiples of
      </p>
      <Choose names={divisors(n)} at={divisors(n).indexOf(d)} on={(i) => own.set({ d: divisors(n)[i], e: 0 })} label="The multiples of which divisor" />
      <Chips before="touch one" of={part} label="The part. Choose a candidate for its one" at={part.indexOf(e)} on={(x) => own.set({ e: x })} />
      <Chips before={`times ${e}`} of={part} label={`Each of them times ${e}`} say={(s) => (e * s) % n} shade={(s) => (good.includes(s) ? "yes" : "off")} />
      <Say high="7em">
        <p className="big">{bad === undefined ? `${e} leaves each of them as it is. It is their one${e === 1 % n ? ", and the one of the whole clock" : ", and it is not 1"}.` : `${e} is not their one: ${e} · ${bad} = ${e * bad}, and this is ${(e * bad) % n}, not ${bad}.`}</p>
        <p>
          {d === n
            ? "This part is 0 alone. Then 0 is its one."
            : is
              ? `The numbers ${d} and ${n} : ${d} = ${n / d} have no common divisor greater than 1. So there is a one${bad === undefined ? "" : ", and you can find it"}. It is a multiple of ${d}${n / d > 1 ? `, and it leaves 1 on division by ${n / d}` : ""}.`
              : `None of them will do. The numbers ${d} and ${n} : ${d} = ${n / d} have the common divisor ${g}. A multiple of ${d} is divisible by ${g}, so it does not leave 1 on division by ${n / d}.`}
        </p>
      </Say>
    </>
  );
}
