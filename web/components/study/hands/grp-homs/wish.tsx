"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, Q8, S3, inverse, leaves, size, upTo } from "../grp-foundations/groups";
import { conjugate, isNormal, isSubgroup, normalClosure } from "../grp-foundations/lattice";
import { Chips, raised } from "../grp-foundations/parts";
import { beside, count } from "../grp-foundations/said";

const GROUPS = [
  { g: S3, name: "the permutations of 1, 2, 3", start: [0, 3] },
  { g: D4, name: "the symmetries of a square", start: [0, 2] },
  { g: Q8, name: "the quaternions", start: [0, 1] },
];

/** The reader wishes that a homomorphism sends just these elements to e. What else has to go there? */
export default function Wish() {
  const [{ which, set, came }, put] = useState({ which: 0, set: GROUPS[0].start, came: [] as number[] });
  const { g } = GROUPS[which];
  const n = (i: number) => g.names[i];
  const all = upTo(size(g));
  const product = leaves(g, set, "ab");
  const lone = set.find((a) => !set.includes(inverse(g, a)));
  const good = isSubgroup(g, set) && isNormal(g, set);
  const moved = set.flatMap((h) => all.map((x) => ({ x, h, to: conjugate(g, x, h) }))).find((c) => !set.includes(c.to));
  const N = normalClosure(g, set);
  const [e, k] = [n(0), size(g) / N.length];
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={which} on={(i) => put({ which: i, set: GROUPS[i].start, came: [] })} label="Which group" />
      <p>Touch the elements that shall go to the identity. All others shall not.</p>
      <Chips names={g.names} look={(i) => (came.includes(i) ? "soft" : set.includes(i) ? "on" : undefined)} on={(i) => put({ which, set: set.includes(i) ? set.filter((x) => x !== i) : [...set, i].sort((a, b) => a - b), came: [] })} label="The elements of the group" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.4em" } as React.CSSProperties}>
        <p className="big">{good ? "This wish can be fulfilled." : "No homomorphism does this."}</p>
        <p>
          {good
            ? `The set is a normal subgroup N, and a ↦ aN sends just its elements to the identity. There are ${count(k, "coset")}, so the image has ${count(k, "element")}.${k === 1 ? " Everything is forgotten." : N.length === 1 ? " Nothing is forgotten: the map is injective." : ""}`
            : !set.includes(0)
              ? `${e} always goes to the identity, and it is missing.`
              : product
                ? `If ${n(product.a)} ${product.a === product.b ? "goes" : `and ${n(product.b)} go`} to the identity, so does ${beside(n(product.a), n(product.b))} = ${n(product.out)}.`
                : lone !== undefined
                  ? `With ${n(lone)} its inverse ${n(inverse(g, lone))} must go there too.`
                  : raised(`The set is a subgroup. But let t = ${n(moved!.x)}. If ${n(moved!.h)} goes to the identity, so does t · ${n(moved!.h)} · t⁻¹ = ${n(moved!.to)}.`)}
        </p>
        <p>{!good && (N.length === size(g) ? "If one adds all that must come along, one gets the whole group. So only the trivial homomorphism is left." : `If one adds all that must come along, one gets ${N.length === 1 ? `only ${e}` : `${N.length} elements`}.`)}</p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={good} onClick={() => put({ which, set: N, came: N.filter((x) => !set.includes(x)) })}>
          Add what must come along
        </button>
      </p>
    </>
  );
}
