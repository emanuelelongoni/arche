"use client";

import { Scrub, kept } from "../kit";
import { Chips, Choose, Say, Up, raised } from "../ring-shared/parts";
import { failure, power, row } from "./residues";

const own = kept({ m: 6, k: 3 });
const GIVEN = [
  { name: "an accident", m: 6, k: 3 },
  { name: "a law", m: 3, k: 9 },
  { name: "neither", m: 4, k: 4 },
];

/** The formula (a + b)ᵏ = aᵏ + bᵏ on a clock of the reader's own, and beside it with the letter X. */
export default function OwnFormula() {
  const { m, k } = own.use();
  const r = row(k, m);
  const bad = failure(m, k);
  const law = r.slice(1, -1).every((c) => !c);
  const left = r.slice(1, -1).findIndex(Boolean) + 1;
  const e = raised(k);
  return (
    <Up>
      <p>
        A clock with <Scrub value={m} min={2} max={12} px={22} label="Hours of the clock" on={(to) => own.set({ m: to })} /> hours, and the exponent <Scrub value={k} min={2} max={12} px={22} label="The exponent" on={(to) => own.set({ k: to })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m && g.k === k)} on={(i) => own.set({ m: GIVEN[i].m, k: GIVEN[i].k })} label="An example" />
      <p>
        The coefficients of (<i>X</i> + 1){e} on this clock:
      </p>
      <Chips of={r} label={`The coefficients of the power ${k} of X + 1, modulo ${m}`} shade={(c, i) => (i === 0 || i === k ? undefined : c ? "warm" : "off")} />
      <Say high="8.5em">
        <p className="big">{law ? "The middle is empty. The formula is a law." : bad ? "The formula is false on this clock." : "Every pair of hours obeys, and yet it is no law."}</p>
        <p>
          {bad &&
            `For example (${bad[0]} + ${bad[1]})${e} leaves ${power((bad[0] + bad[1]) % m, k, m)}, and ${bad[0]}${e} + ${bad[1]}${e} leaves ${(power(bad[0], k, m) + power(bad[1], k, m)) % m}. `}
          {law
            ? `It holds for the hours, and also for X and 1, because every number in the middle is divisible by ${m}.`
            : `In the middle a coefficient ${r[left]} is left. So (X + 1)${e} is not X${e} + 1.`}{" "}
          {!law && !bad && "Each hour of this clock is its own power, so nothing happens to it. This is not so for a letter."}
        </p>
      </Say>
    </Up>
  );
}
