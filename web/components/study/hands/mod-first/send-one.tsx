"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, gcd, mod, upTo } from "../ring-quotient/integers";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 6, m: 9, x: 3 },
  { n: 6, m: 9, x: 2 },
  { n: 4, m: 12, x: 9 },
  { n: 5, m: 7, x: 1 },
];

/** A map from one clock to another that respects sums: it is known by where 1 goes, and some places may not be allowed. */
export default function SendOne() {
  const [{ n, m, x }, set] = useState(GIVEN[0]);
  const g = gcd(n, m);
  const end = mod(n * x, m);
  const good = upTo(g).map((k) => (k * m) / g);
  return (
    <>
      <p>
        From a clock with <Scrub value={n} min={2} max={12} label="The hours of the first clock" on={(v) => set({ n: v, m, x })} /> hours to one with <Scrub value={m} min={1} max={24} label="The hours of the second clock" on={(v) => set({ n, m: v, x: Math.min(x, v - 1) })} />. Let 1 go to <Scrub value={x} min={0} max={m - 1} label="Where 1 goes" on={(v) => set({ n, m, x: v })} />. If sums are to be respected, this decides where the others go: </p>
      <Choose names={GIVEN.map((v) => `${v.n} to ${v.m}, by ${v.x}`)} at={GIVEN.findIndex((v) => v.n === n && v.m === m && v.x === x)} on={(i) => set(GIVEN[i])} label="A map to begin with" />
      <div className="places" style={{ "--n": 13, "--few": 5 } as React.CSSProperties}>
        {upTo(n + 1).map((k) => (
          <span key={k} data-on={k === n ? (end ? "none" : "full") : "part"}>
            <span>
              {k === n ? `${k} = 0` : k}
              <small>↦ {mod(k * x, m)}</small>
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{end ? "No map that respects sums does this." : "This is a linear map."}</p>
        <p>
          {end
            ? `On the first clock ${n} is the hour 0, which must go to 0. But ${n} · ${x} = ${n * x} is the hour ${end} of the second clock.`
            : `On the first clock ${n} times 1 is 0, and on the second ${n} times ${x} is 0 too, for ${n} · ${x} = ${n * x}${n * x ? ` is a multiple of ${m}` : ""}.`}
        </p>
        <p>
          {m === 1
            ? "The second clock has only the hour 0, so there is only one linear map."
            : g === 1
              ? `Since ${n} and ${m} have no common divisor greater than 1, ${m} divides ${n}x only if ${m} divides x. So 1 can go only to 0, and the only linear map sends everything to 0.`
              : g === m
                ? `Here 1 can go to every hour, for ${n} is a multiple of ${m}. So there are ${g} linear maps.`
                : `Here 1 can go to ${g > 8 ? `the ${g} multiples of ${m / g}` : and(good)}, for ${n}x is a multiple of ${m} exactly if ${n === g ? "x" : `${n / g}x`} is a multiple of ${m / g}${n === g ? "" : `. As ${n / g} and ${m / g} have no common divisor greater than 1, this means that ${m / g} divides x`}. So there are ${g} linear maps.`}
        </p>
      </div>
    </>
  );
}
