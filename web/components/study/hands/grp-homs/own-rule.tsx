"use client";

import { Scrub, kept } from "../kit";
import { mod, upTo } from "../grp-foundations/groups";
import { and } from "../grp-foundations/said";

const own = kept({ n: 6, m: 4, x: 0 });

/** The rule that sends the coset x + nℤ to x + mℤ: do all names of one coset give the same value? */
export default function OwnRule() {
  const { n, m, x } = own.use();
  const names = upTo(6).map((i) => x + i * n);
  const values = names.map((v) => mod(v, m));
  const all = [...new Set(upTo(m).map((i) => mod(x + i * n, m)))];
  const good = n % m === 0;
  return (
    <>
      <p>
        Divide ℤ by the multiples of <Scrub value={n} min={1} max={24} label="The subgroup N" on={(v) => own.set({ n: v, x: Math.min(x, v - 1) })} />, and send the coset of an integer to its remainder modulo <Scrub value={m} min={1} max={12} label="The modulus of the values" on={(v) => own.set({ m: v })} />. Look at the coset of <Scrub value={x} min={0} max={n - 1} label="The number that names the coset" on={(v) => own.set({ x: v })} />.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.6em" } as React.CSSProperties}>
        <p>
          Names of this coset: {names.join(", ")}, …
          <br />
          Their values: {values.join(", ")}, …
        </p>
        <p className="big">{good ? "One coset, one value: the rule is a map." : `One coset, ${all.length} values: the rule is no map.`}</p>
        <p>
          {good
            ? `For ${n} goes to 0 modulo ${m}, and with it every multiple of ${n}. So one may add such a multiple, and the value stays.${n === m ? " Here only 0 of the quotient goes to 0." : ` But something of the kernel is left over: ${m} names another coset than 0, and it has the same value.`}`
            : `For ${n} has the value ${mod(n, m)}, not 0. This spoils every coset, not only this one. The values here are ${and(all.sort((a, b) => a - b))}.`}
        </p>
      </div>
    </>
  );
}
