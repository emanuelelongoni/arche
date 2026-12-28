"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { list } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { circle } from "../comb-graphs/graph";
import { Net, usePairs } from "../comb-graphs/net";
import { binom } from "../comb-tally/count";
import { bell } from "./series";

const NAMES = ["Anna", "Boris", "Clara", "David", "Emil", "Fanny", "Greta"];

/** The reader seats the guests; the last one asks who does not sit with them. */
export default function Tables() {
  const [n, come] = useState(4);
  // For each guest the least guest at the same table.
  const [t, set] = useState([0, 1, 1, 0, 4, 5, 6]);
  const tidy = (s: number[]) => s.map((x) => s.indexOf(x));
  const two = usePairs((a, b) => {
    // The first goes to the table of the second, or, if they sit together, to a table alone.
    const s = t.map((x) => x + 10);
    s[a] = t[a] === t[b] ? 99 : s[b];
    set(tidy(s));
  });
  const tables = [...new Set(t.slice(0, n))].map((x) => upTo(n).filter((g) => t[g] === x));
  const last = n - 1;
  const away = upTo(last).filter((g) => t[g] !== t[last]);
  const k = away.length;
  const l = tables.flatMap((b) => b.flatMap((x, i) => b.slice(i + 1).map((y) => [x, y])));
  const ways = binom(last, k) * bell(k);
  return (
    <>
      <p>
        <Scrub value={n} min={1} max={7} px={26} label="How many guests" on={(v) => { two.drop(); come(v); set(tidy(t.map((x, i) => (i < v ? x : 10 + i)))); }} /> {n === 1 ? "guest" : "guests"}. Press one and then another: the first sits down with the second. If they sit together already, the first takes a table alone.
      </p>
      <div className="duo">
        <Net g={{ n, l }} at={circle(n, 200, 150, n === 1 ? 0 : 112)} W={400} H={300} r={23} press={two.press} held={two.held} names={(x) => NAMES[x][0]} look={(x) => (x === last ? "spot--on" : "")} label={`The tables: ${tables.map((b) => list(b.map((x) => NAMES[x]))).join("; ")}`} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{n === 1 ? `${NAMES[last]} sits alone.` : k ? `Not with ${NAMES[last]}: ${list(away.map((x) => NAMES[x]))}.` : `Everybody sits with ${NAMES[last]}.`}</p>
          <p>
            {k === 0
              ? "Nobody is left over, and there is one way for this."
              : `${binom(last, k) === 1 ? `There is one way to choose ${last > 1 ? `all ${last} others` : "the other guest"}` : `There are ${binom(last, k)} ways to choose ${k} of the ${last} others`}, and ${bell(k) === 1 ? "one way" : `${bell(k)} ways`} for ${k === 1 ? "this one" : "these"} to sit. So yours is one of ${binom(last, k)}\u00a0·\u00a0${bell(k)}\u00a0=\u00a0${ways}.`}
          </p>
          <p>
            {n > 4
              ? `Do this for every number from 0 to ${last}, and add up: then you have all ways for ${n} guests.`
              : `All ways for ${n}, by the number of those who do not sit with ${NAMES[last]}: ${upTo(n).map((j) => binom(last, j) * bell(j)).join(" + ")}${n > 1 ? ` = ${bell(n)}` : ""}.`}
          </p>
        </div>
      </div>
    </>
  );
}
