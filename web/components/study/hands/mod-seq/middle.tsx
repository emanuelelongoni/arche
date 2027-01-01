"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd, upTo } from "../ring-quotient/integers";
import { hits } from "./seq";
import "../ring-quotient/cells.css";

const GIVEN = [
  { name: "3 and 1 on five hours", n: 5, a: 3, b: 2, c: 1 },
  { name: "0 and 0, with 1 between", n: 4, a: 0, b: 1, c: 0 },
  { name: "2 and 1 on four hours", n: 4, a: 2, b: 0, c: 1 },
  { name: "2 and 1, with 1 between", n: 4, a: 2, b: 1, c: 1 },
];

/** A map of pairs of hours that keeps the first place, given by two ends and a number between them: where the pairs arrive. */
export default function Middle() {
  const [{ n, a, b, c }, set] = useState<Omit<(typeof GIVEN)[0], "name">>(GIVEN[1]);
  const h = hits(n, a, b, c);
  const die = h[0];
  const [da, dc] = [gcd(a, n), gcd(c, n)];
  const good = da * dc === 1;
  const go = (m: number) => set({ n: m, a: Math.min(a, m - 1), b: Math.min(b, m - 1), c: Math.min(c, m - 1) });
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={2} max={6} label="How many hours" on={go} /> hours let the middle map send (x, y) to (<Scrub value={a} min={0} max={n - 1} label="The left end" on={(v) => set({ n, a: v, b, c })} /> · x + <Scrub value={b} min={0} max={n - 1} label="The number between" on={(v) => set({ n, a, b: v, c })} /> · y, <Scrub value={c} min={0} max={n - 1} label="The right end" on={(v) => set({ n, a, b, c: v })} /> · y). In each place stands how many pairs arrive there.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && g.a === a && g.b === b && g.c === c)} on={(i) => set(GIVEN[i])} label="A map to begin with" />
      <div className="places" style={{ "--n": n, "--few": n } as React.CSSProperties}>
        {upTo(n * n).map((i) => {
          const k = h[(n - 1 - Math.floor(i / n)) * n + (i % n)];
          return (
            <span key={i} data-on={k ? (k === 1 ? "part" : "full") : "none"}>
              {k || ""}
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>
          The left end kills {da === 1 ? "only 0" : `${da} hours`}, and the right end {dc === 1 ? "only 0" : `${dc} hours`}. The place (0, 0) is below on the left, and {die === 1 ? "only (0, 0) goes there" : `${die} pairs go there`}.
        </p>
        <p className="big">{good ? "The middle map is bijective." : "The middle map is not bijective."}</p>
        <p>
          {good
            ? "It is so whatever number stands between. Pull it, and the pairs arrive elsewhere, but still one in each place."
            : die === da * dc
              ? `As many pairs are lost in the middle as the two ends together allow: ${da} · ${dc} = ${die}.`
              : `The ends would allow ${da} · ${dc} = ${da * dc} lost pairs, but the number between saves some. So the ends do not say how much is lost in the middle.`}
        </p>
      </div>
    </>
  );
}
