"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { listed } from "../grp-shared/board";
import { allowed, fits, test } from "./numbers";
import { primesOf } from "./sylow";

const MOST = 400;
/** What is known about the orders up to two hundred that pass the four tests. */
const SAID: Record<number, string> = {
  56: "Then count elements: eight subgroups of order 7 leave room for only one of order 8.",
  60: "And here there is a simple group, A₅.",
  168: "And here there is a simple group.",
};
const next = (n: number) => {
  let m = n + 1;
  while (m <= MOST && test(m).by) m++;
  return m;
};

/** The four tests, run on one number in their order. */
export default function Forbid() {
  const [n, put] = useState(36);
  const { by, p } = test(n);
  const ps = primesOf(n);
  const ks = by > 3 || !by ? ps.map((q) => ({ q, ks: allowed(n, q).filter((k) => k > 1) })) : [];
  const after = next(n);
  const lines = [
    { ok: `${n} is not a power of a prime.`, no: ps[0] === n ? `${n} is a prime. A simple group with ${n} elements is cyclic, and it is abelian.` : `${n} is a power of ${p}. The centre of such a group is not trivial, and the group is abelian or not simple.` },
    { ok: "It is not twice an odd number.", no: `It is twice the odd number ${n / 2}. So there is a normal subgroup of index 2.` },
    { ok: "For each prime some number greater than 1 is allowed.", no: `For the prime ${p} only 1 is allowed. So this Sylow subgroup is normal.` },
    { ok: `For each prime one of them is large enough: ${listed(ks.map(({ q, ks }) => `${ks.find((k) => fits(n, k))} for ${q}`))}.`, no: `For the prime ${p} only ${listed(allowed(n, p ?? 2).filter((k) => k > 1)).replace(" and ", " or ")} ${allowed(n, p ?? 2).length > 2 ? "are" : "is"} allowed. That is too few things to move: ${n} does not divide half of ${listed(allowed(n, p ?? 2).filter((k) => k > 1).map((k) => `${k}!`)).replace(" and ", " or ")}.` },
  ];
  return (
    <>
      <p className="big">
        A simple group with <Scrub value={n} min={2} max={MOST} px={6} label="The number of elements" on={put} /> elements that is not abelian?
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        {lines.slice(0, by || 4).map((l, i) => (
          <p key={i}>
            {i + 1}. {i + 1 === by ? l.no : l.ok}
          </p>
        ))}
        <p className="big">{by ? `No. Test ${by} says so.` : "The four tests are silent."}</p>
        {!by && <p>{SAID[n] ?? "That proves nothing in either direction. Somebody has to find a better argument, or a group."}</p>}
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={after > MOST} onClick={() => put(after)}>
          The next silent number
        </button>
      </p>
    </>
  );
}
