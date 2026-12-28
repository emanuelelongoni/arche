"use client";

import { useState } from "react";
import { Boxes, Pick, count } from "../grp-shared/board";
import { type Group, alternating, closure, conjugate, dihedral, elements, mul, named, normaliser, order, same, subName, symmetric } from "../grp-shared/groups";

const [S4, D4, D6] = [symmetric(4, "S₄"), dihedral(4, "D₄"), dihedral(6, "D₆")];
const of = (g: Group, ...xs: string[]) => closure(g, xs.map((x) => named(g, x)));
const A4 = of(S4, "(1 2 3)", "(1 2 4)");
export const PLACES = [
  { name: "order 3 in A₄", big: "S₄", inner: "A₄", g: S4, n: A4, p: of(S4, "(1 2 3)"), first: "(1 4)" },
  { name: "order 2 in S₃", big: "D₆", inner: "a copy of S₃", g: D6, n: of(D6, "r²", "s"), p: of(D6, "s"), first: "r" },
  { name: "order 2 in four", big: "D₄", inner: "the subgroup of e, r², s and r²s", g: D4, n: of(D4, "r²", "s"), p: of(D4, "s"), first: "r" },
];
/** An element of n that carries p to the same place as x, if there is one; e if x carries p to itself. */
export const helper = (g: Group, n: number[], p: number[], x: number) => n.find((y) => same(conjugate(g, y, p), conjugate(g, x, p)));

/** Away with g, and back with an element of the normal subgroup. */
export default function Back() {
  const [{ at, x }, put] = useState({ at: 0, x: named(S4, "(1 4)") });
  const { g, n, p, big, inner } = PLACES[at];
  const keep = normaliser(g, p);
  const h = helper(g, n, p, x);
  const y = h === undefined ? undefined : mul(g, g.inv[h], x);
  const reached = elements(g).filter((z) => helper(g, n, p, z) !== undefined).length;
  const there = subName(g, conjugate(g, x, p));
  return (
    <>
      <p>
        The group is {big}, and N is {inner}. Press an element g, and it carries P away.
      </p>
      <Pick what="P has" names={PLACES.map((q) => q.name)} at={at} on={(i) => put({ at: i, x: named(PLACES[i].g, PLACES[i].first) })} label="Which P" />
      <div className="duo duo--top">
        <Boxes g={g} sets={[n, elements(g).filter((z) => !n.includes(z))]} label="The elements of the group" head={(i) => (i ? "outside N" : "N")} mark={(z) => (p.includes(z) ? "on" : keep.includes(z) ? "found" : undefined)} now={x} onEl={(z) => put({ at, x: z })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {keep.includes(x) ? (
            <>
              <p className="big">{g.names[x]} carries P to itself.</p>
              <p>There is no way back to look for: take x = e and y = {g.names[x]}. Press an element without a colour.</p>
            </>
          ) : h === undefined ? (
            <>
              <p className="big">No way back.</p>
              <p>
                {g.names[x]} carries P to {there}. This lies in N, but no element of N carries P there, for N is abelian. P is not a Sylow subgroup of N.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                {g.names[x]} carries P to {there}.
              </p>
              <p>
                {h === x ? `It lies in N itself. So take x = ${g.names[x]} and y = e.` : `So does x = ${g.names[h]}, which lies in N. Then y = x⁻¹g = ${g.names[y!]} carries P to itself, and ${g.names[x]} = ${g.names[h]} · ${g.names[y!]}.`}
              </p>
            </>
          )}
          <p>
            Green is P, and with orange its normaliser, {count(keep.length, "element")}. {reached === order(g) ? `All ${order(g)} elements of ${big} are products xy of this kind.` : `Only ${reached} of the ${order(g)} elements are products xy of this kind.`}
          </p>
        </div>
      </div>
    </>
  );
}
