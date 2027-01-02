"use client";

import { useState } from "react";
import { Boxes, Count, Pick, count } from "../grp-shared/board";
import { alternating, conjugate, conjugates, dihedral, families, inside, leftCosets, moved, order, orbits, subName, symmetric } from "../grp-shared/groups";
import { primesOf, sylows } from "./sylow";

const GROUPS = [symmetric(4, "S₄"), symmetric(3, "S₃"), alternating(4, "A₄"), dihedral(6, "D₆")];
const KINDS = GROUPS.map(families);
/** Of each family of subgroups one that does not lie in P, if there is one: then P itself does not stay. */
const choices = (at: number, p: number) => KINDS[at].map((h) => conjugates(GROUPS[at], h).find((c) => !inside(c, sylows(GROUPS[at], p)[0])) ?? h);

/** A subgroup H moves the cosets of a Sylow subgroup P. A coset that stays gives a conjugate of P around H. */
export default function OwnPlace() {
  const [{ at, p, h: which }, put] = useState({ at: 0, p: 2, h: 1 });
  const g = GROUPS[at];
  const hs = choices(at, p);
  const h = hs[which];
  const P = sylows(g, p)[0];
  const sets = leftCosets(g, P);
  const go = orbits(sets.length, h.map((x) => moved(g, x, sets)));
  const still = go.filter((o) => o.length === 1).map(([i]) => i);
  const ps = primesOf(order(g));
  const power = h.length === 1 || primesOf(h.length).join() === `${p}`;
  const first = still[0];
  const a = first === undefined ? 0 : sets[first][0];
  const around = conjugate(g, a, P);
  return (
    <>
      <p>P is a Sylow subgroup for the prime you choose, and the boxes are its left cosets. Choose H, and it moves them.</p>
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={at} on={(i) => put({ at: i, p: 2, h: 1 })} label="Which group" />
      <Pick what="The prime" names={ps} at={ps.indexOf(p)} on={(i) => put({ at, p: ps[i], h: which })} label="Which prime" />
      <Pick what="H is" names={hs.map((x) => subName(g, x))} at={which} on={(i) => put({ at, p, h: i })} label="Which subgroup" />
      <div className="duo duo--top">
        <Boxes g={g} sets={sets} label="The cosets of P" head={(i) => (still.includes(i) ? (i ? "stays" : "P stays") : `${i ? "" : "P, "}one of ${go.find((o) => o.includes(i))!.length} that move`)} tone={(i) => (still.includes(i) ? "on" : undefined)} mark={(x, i) => (i === first && a === x ? "found" : undefined)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
          <p className="big">
            {still.length === sets.length ? "Every coset stays." : still.length ? `${Count(still.length, "coset stays", "cosets stay")}.` : "No coset stays."}
          </p>
          <p>
            {sets.length} = {go.map((o) => o.length).sort((x, y) => x - y).join(" + ")}.{" "}
            {power ? `H has ${count(h.length, "element")}, a power of ${p}. So each orbit has 1 member or a multiple of ${p}, and ${p} does not divide ${sets.length}. One had to stay.` : `H has ${h.length} elements, and this is no power of ${p}. Nothing has to stay.`}
          </p>
          <p>
            {still.length
              ? `${a ? `The coset ${g.names[a]} P stays, so H lies in ${g.names[a]} P ${g.names[g.inv[a]]} = ${subName(g, around)}.` : `P itself stays, so H lies in P = ${subName(g, P)}.`}${power && h.length === P.length ? " It has as many elements, so H is this conjugate." : ""}`
              : `H lies in no conjugate of P = ${subName(g, P)}. It could not: ${h.length} does not divide ${P.length}.`}
          </p>
          {still.length > 1 && <p>Several cosets stay, and each gives a conjugate around H. Some of these may be the same.</p>}
        </div>
      </div>
    </>
  );
}
