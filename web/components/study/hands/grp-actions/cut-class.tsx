"use client";

import { useState } from "react";
import { Boxes, Pick, count, listed, type Mark } from "../grp-shared/board";
import { alternating, centraliser, classes, closure, dihedral, elements, named, order, perm, generated, symmetric } from "../grp-shared/groups";

const [S4, A4, D5, D6] = [symmetric(4, "S₄"), alternating(4, "A₄"), dihedral(5, "D₅"), dihedral(6, "D₆")];
/** The maps z ↦ az + b of the remainders modulo 7, with a among 1, 2, 4. */
const F21 = generated("the 21 maps az + b", 7, [perm(7, [1, 2, 3, 4, 5, 6, 7]), perm(7, [2, 3, 5], [4, 7, 6])]);
const four = (g: typeof S4) => closure(g, [named(g, "(1 2)(3 4)"), named(g, "(1 3)(2 4)")]);
export const PAIRS = [
  { name: "A₄ in S₄", g: S4, n: closure(S4, [named(S4, "(1 2 3)"), named(S4, "(1 2 4)")]) },
  { name: "V₄ in A₄", g: A4, n: four(A4) },
  { name: "V₄ in S₄", g: S4, n: four(S4) },
  { name: "turns in D₅", g: D5, n: closure(D5, [1]) },
  { name: "turns in D₆", g: D6, n: closure(D6, [1]) },
  { name: "7 of 21", g: F21, n: closure(F21, [elements(F21).find((x) => closure(F21, [x]).length === 7)!]) },
];
const FIRST = [4, 1, 1, 1, 3, 1];

/** A class of the whole group inside a normal subgroup, cut by conjugation with the subgroup alone. */
export default function CutClass() {
  const [{ at, x }, put] = useState({ at: 0, x: PAIRS[0].n[FIRST[0]] });
  const { g, n } = PAIRS[at];
  const all = classes(g, n).sort((a, b) => a.length - b.length || a[0] - b[0]);
  const mine = all.find((c) => c.includes(x))!;
  const pieces = classes(g, mine, n);
  const with_ = centraliser(g, x);
  const outside = with_.filter((y) => !n.includes(y));
  const index = order(g) / n.length;
  const looks: Mark[] = ["on", "other", "found"];
  const seven = at === 5;
  const four = at === 1 || at === 2;
  return (
    <>
      <p>{four && "V₄ consists of e and the three products of two disjoint transpositions. "}{seven ? "Here G has 21 elements and N the seven of them that shift, z ↦ z + b, written as permutations of seven places. " : ""}The boxes are the classes of G that lie in N. Press an element x: its class is cut into the classes of N, one colour for each.</p>
      <Pick what="N is" names={PAIRS.map((p) => p.name)} at={at} on={(i) => put({ at: i, x: PAIRS[i].n[FIRST[i]] })} label="Which normal subgroup" />
      <div className="duo duo--top">
        <Boxes g={g} sets={all} label="Classes of G in N" head={(i) => (all[i] === mine ? `${count(pieces.length, "piece")} of ${pieces[0].length}` : count(all[i].length, "element"))} tone={(i) => (all[i] === mine ? "on" : undefined)} mark={(y, i) => (all[i] === mine ? looks[pieces.findIndex((p) => p.includes(y))] : undefined)} now={x} onEl={(y) => put({ at, x: y })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{pieces.length === 1 ? "The class stays whole." : `The class falls into ${pieces.length} pieces.`}</p>
          <p>
            {outside.length ? `With ${g.names[x]} commute ${count(outside.length, "element")} outside N${outside.length < 7 ? `: ${listed(outside.map((y) => g.names[y]))}` : ""}.` : `Nothing outside N commutes with ${g.names[x]}.`}
          </p>
          <p>
            N has index {index}. The products of an element of N and one that commutes with x are {count((n.length * with_.length) / (with_.length - outside.length), "element")}. So {order(g)}/{(n.length * with_.length) / (with_.length - outside.length)} = {pieces.length}.{" "}
            {pieces.length > 1 && pieces.length < index ? "Neither one nor all: the index is no prime." : ""}
          </p>
        </div>
      </div>
    </>
  );
}
