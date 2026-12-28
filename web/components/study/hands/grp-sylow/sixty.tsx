"use client";

import { useState } from "react";
import { Boxes, Chip, Pick, listed, ways } from "../grp-shared/board";
import { alternating, closure, conjugate, elements, named, same } from "../grp-shared/groups";
import { sylows } from "./sylow";

const A5 = alternating(5, "A₅");
const SIZES = [1, 2, 3, 4, 5, 6, 10, 12, 60];
const NEVER = [15, 20, 30];

/** Two elements of A₅, and what they generate. The hunt is for a subgroup of small index. */
function Hunt() {
  const [{ two, met }, put] = useState({ two: [named(A5, "(1 2 3)"), named(A5, "(1 2)(3 4)")], met: [12] });
  const h = closure(A5, two);
  const press = (x: number) => {
    const next = two.includes(x) ? two.filter((y) => y !== x) : [...two.slice(-1), x];
    const size = closure(A5, next).length;
    put({ two: next, met: met.includes(size) ? met : [...met, size] });
  };
  const index = 60 / h.length;
  return (
    <>
      <p>Press two of the sixty even permutations. Green is the subgroup that they generate. Look for large ones.</p>
      <div className="duo duo--top">
        <Boxes g={A5} sets={[elements(A5)]} label="The elements of A₅" mark={(x) => (two.includes(x) ? "found" : h.includes(x) ? "on" : undefined)} onEl={press} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            {two.length ? `${listed(two.map((x) => A5.names[x]))} generate${two.length === 1 ? "s" : ""} ${h.length === 60 ? "everything" : `${h.length} ${h.length === 1 ? "element" : "elements"}`}.` : "Nothing is chosen, and e is left."}
          </p>
          <p>
            {index === 1 ? "So these two together lie in no smaller subgroup." : index === 5 ? "The index is 5. So A₅ moves five cosets, and here are five things." : index === 6 ? "The index is 6. So A₅ moves six cosets." : `The index is ${index}.`}
          </p>
          <div className="boxes" role="group" aria-label="Orders of subgroups found so far">
            {[...SIZES, ...NEVER].sort((a, b) => a - b).map((k) => (
              <Chip key={k} name={k} mark={met.includes(k) ? "on" : "pale"} />
            ))}
          </div>
          <p style={{ marginTop: 9 }}>
            {met.length < SIZES.length ? `${met.length === 1 ? "One order" : `${met.length} orders`} found so far. The divisors of 60 stand here, and three of them occur nowhere.` : "All are found that there are. 15, 20 and 30 are missing, and with them the indices 4, 3 and 2."}
          </p>
        </div>
      </div>
    </>
  );
}

const SIX = sylows(A5, 5);
const GIVEN = ["(1 2 3)", "(1 2)(3 4)", "(1 2 3 4 5)", "(1 2 3 5 4)"].map((x) => named(A5, x));
/** One permutation of five things, and what it does to the six subgroups of order 5. */
function Six() {
  const [x, put] = useState(GIVEN[0]);
  const to = SIX.map((s) => SIX.findIndex((t) => same(t, conjugate(A5, x, s))));
  const still = to.filter((j, i) => i === j).length;
  const five = A5.perms[x];
  const kept = five.filter((j, i) => i === j).length;
  return (
    <>
      <p>One element of A₅ moves five numbers, and at the same time the six subgroups of order 5. Press any element in the boxes, or take one of these.</p>
      <Pick what="The element" names={GIVEN.map((y) => A5.names[y])} at={GIVEN.indexOf(x)} on={(i) => put(GIVEN[i])} label="Which element" />
      <div className="duo duo--top">
        <Boxes g={A5} sets={SIX} label="The six subgroups of order 5" head={(i) => (to[i] === i ? `${i + 1} stays` : `${i + 1} → ${to[i] + 1}`)} tone={(i) => (to[i] === i ? "on" : undefined)} now={x} onEl={put} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">Five numbers: {ways(five)}.</p>
          <p className="big">Six subgroups: {ways(to)}.</p>
          <p>
            {x === 0
              ? "Only e moves nothing, here and there."
              : `Of six points A₅ could also keep one and move the other five. Then ${A5.names[x]} would leave ${kept + 1} of the six in place. Here it leaves ${still}.${kept + 1 === still ? " For this element there is no difference. Try one of order 3." : " So this is another way to sit in A₆."}`}
          </p>
        </div>
      </div>
    </>
  );
}

export default function Sixty({ show = "hunt" }: { show?: "hunt" | "six" }) {
  return show === "hunt" ? <Hunt /> : <Six />;
}
