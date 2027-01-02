"use client";

import { Fragment, useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { allowed, factors, index, inside, need, passing } from "./orders";
import "./classification.css";

const LIST = passing(1000);
interface Prime { p: number; a: number; ks: number[] }
const primes = (n: number): Prime[] => factors(n).map(([p, a]) => ({ p, a, ks: allowed(n, p, a).filter((k) => inside(n, k)) }));
/** Why these numbers of Sylow subgroups cannot be: no room, or too large for an alternating group. Or the group is one of those. */
function judged(n: number, ps: Prime[], ks: number[]) {
  const total = ps.reduce((t, { p, a }, i) => t + need(p, a, ks[i]), 0);
  const big = ks.find((k) => index(n, k) > 1 && index(n, k) < k);
  const all = ks.find((k) => index(n, k) === 1);
  return { total, big, all, out: total > n - 1 || !!big };
}

/** An order that passes the tests: the reader chooses among the allowed numbers of Sylow subgroups, and sees how much room they need. */
export default function Room() {
  const [{ i, at }, set] = useState({ i: LIST.indexOf(280), at: [0, 0, 0] });
  const n = LIST[i];
  const ps = useMemo(() => primes(n), [n]);
  const ks = ps.map((r, j) => r.ks[at[j]]);
  const { total, big, all } = judged(n, ps, ks);
  const [ways, left] = useMemo(() => {
    const every = ps.reduce<number[][]>((t, r) => t.flatMap((x) => r.ks.map((k) => [...x, k])), [[]]);
    return [every.length, every.filter((x) => !judged(n, ps, x).out).length];
  }, [n, ps]);
  const wide = Math.max(total, n - 1);
  return (
    <>
      <p>
        <Scrub value={i} min={0} max={LIST.length - 1} px={16} label="An order that passes the tests" show={(v) => LIST[v]} on={(v) => set({ i: v, at: primes(LIST[v]).map(() => 0) })} /> passes the four tests. Choose the numbers of Sylow subgroups.
      </p>
      <div className="counts">
        {ps.map((r, j) => (
          <Fragment key={r.p}>
            <span>
              order {r.p ** r.a}
            </span>
            <Choose names={r.ks} at={at[j]} on={(k) => set({ i, at: ps.map((_, m) => (m === j ? k : at[m] ?? 0)) })} label={`How many subgroups of order ${r.p ** r.a}`} />
          </Fragment>
        ))}
      </div>
      <div className="places" role="img" aria-label={`Needed: at least ${total} elements. There are ${n - 1} besides e.`}>
        {ps.map((r, j) => (
          <span key={r.p} style={{ flex: `${need(r.p, r.a, ks[j])} 1 0` }}>
            {need(r.p, r.a, ks[j]) / wide > 0.07 && need(r.p, r.a, ks[j])}
          </span>
        ))}
        {total < n - 1 && <span className="places__left" style={{ flex: `${n - 1 - total} 1 0` }} />}
        <i data-n={`${n - 1} besides e`} style={{ left: `calc(${(100 * (n - 1)) / wide}% - 3px)` }} />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">{total > n - 1 ? "There is no room." : big ? <>Too large for A<sub>{big}</sub>.</> : all ? <>This is A<sub>{all}</sub>.</> : "There is room."}</p>
        <p>
          The Sylow subgroups need at least {total} elements besides e, and there are {n - 1}.
          {total <= n - 1 && big && ` But a simple group with ${big} Sylow subgroups for one prime would lie in the alternating group of ${big} things with index ${index(n, big)}. That group is simple, so it has no subgroup of index less than ${big}, except itself.`}
          {total <= n - 1 && !big && all && ` A simple group of this order with ${all} Sylow subgroups for one prime is the whole alternating group of ${all} things.`}
        </p>
        <p>
          {left === 0 ? `This is so for ${ways === 1 ? "the only choice" : ways === 2 ? "both choices" : `all ${ways} choices`}. No group of order ${n} is simple.` : `${ways === 1 ? "The only choice is left" : `Of the ${ways} choices ${left} ${left === 1 ? "is" : "are"} left`} after the two arguments of room and of index. Here one needs other reasons, or a simple group.`}
        </p>
      </div>
    </>
  );
}
