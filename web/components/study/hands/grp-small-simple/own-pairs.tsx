"use client";

import { kept } from "../kit";
import { Boxes, Pick, count, listed } from "../grp-shared/board";
import { alternating, centraliser, classes, dihedral, elements, leftCosets, mul, named, order, symmetric } from "../grp-shared/groups";
import { involutions, known, pairsFor } from "./pairs";

const GROUPS = [dihedral(5, "D₅"), alternating(5, "A₅"), symmetric(4, "S₄"), dihedral(6, "D₆"), alternating(4, "A₄")];
/** One element from each class, for the groups too large to be shown whole. */
const SOME = GROUPS.map((g) => (order(g) > 12 ? classes(g).map((c) => c[0]) : elements(g)));
const KINDS = GROUPS.map((g) => classes(g, involutions(g)).map((c) => c[0]));
const own = kept({ g: 0, z: 1, t: 0 });
const pick = (i: number) => own.set({ g: i, z: i === 1 ? named(GROUPS[1], "(1 2 3)") : 1, t: 0 });
const LETTERS = "The smallest turn is r, and s is a mirror.";

/** The ways to write one element as a product of two of order 2, and the coset in which the first factors lie. */
function Ways() {
  const { g: at, z } = own.use();
  const g = GROUPS[at];
  const pairs = pairsFor(g, z);
  const c = centraliser(g, z);
  const xs = pairs.map(([x]) => x);
  const coset = xs.length ? leftCosets(g, c).find((s) => s.includes(xs[0]))! : [];
  const turned = pairs.length ? mul(g, xs[0], z, g.inv[xs[0]]) : 0;
  return (
    <>
      <p>Press an element g, and see in how many ways it is a product xy of two involutions.</p>
      <Pick what="The group" names={GROUPS.map((k) => k.name)} at={at} on={pick} label="Which group" />
      <div className="duo duo--top">
        <Boxes g={g} sets={[SOME[at], c, ...(xs.length ? [coset] : [])]} label="The elements" head={(i) => ["choose g", "commute with g", "a coset of these, x in green"][i]} mark={(y, i) => (i === 2 && xs.includes(y) ? "on" : undefined)} now={z} onEl={(y) => own.set({ z: y })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {pairs.length ? `${g.names[z]} is such a product in ${pairs.length} ${pairs.length === 1 ? "way" : "ways"}.` : `${g.names[z]} is no product of two involutions.`}
          </p>
          <p>
            {count(c.length, "element")} {c.length === 1 ? "commutes" : "commute"} with it, and this is the bound. {pairs.length === c.length ? "It is reached." : pairs.length ? "It is not reached: in the coset there are elements that are not involutions, or that leave none for y." : "Without a first pair there is nothing to compare."}
          </p>
          {pairs.length > 0 && z > 0 && <p>Each x turns {g.names[z]} into its inverse{turned === z ? ", which here is the same element" : `, ${g.names[turned]}`}. {xs.length > 3 ? "Among the x are" : xs.length === 1 ? "The only x is" : "The x are"} {listed(xs.slice(0, 3).map((x) => g.names[x]))}.</p>}
          {z === 0 && <p>For g = e the two are equal, x = y. The count in the theorem leaves this case out.</p>}
          {(at === 0 || at === 3) && <p className="lab">{LETTERS}</p>}
        </div>
      </div>
    </>
  );
}

/** What the theorem promises for one involution, and what is really there. */
function Bound() {
  const { g: at, t: which } = own.use();
  const g = GROUPS[at];
  const t = KINDS[at][which] ?? KINDS[at][0];
  const { m, n, index, g: best } = known(g, t);
  const conj = classes(g, [t])[0];
  const bound = 2 * m * m;
  return (
    <>
      <p>Now choose an involution t. The two boxes show what commutes with it, and its conjugates.</p>
      <Pick what="The group" names={GROUPS.map((k) => k.name)} at={at} on={pick} label="Which group" />
      <Pick what="t is" names={KINDS[at].map((x) => g.names[x])} at={KINDS[at].indexOf(t)} on={(i) => own.set({ t: i })} label="Which involution" />
      <div className="duo duo--top">
        <Boxes g={g} sets={[centraliser(g, t), conj]} label="What commutes with t, and its conjugates" head={(i) => (i ? `${n} ${n === 1 ? "conjugate" : "conjugates"}` : `m = ${m} commute with t`)} now={t} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {n === 1 ? (
            <>
              <p className="big">t lies in the centre.</p>
              <p>It is its only conjugate, and there is no pair to count. The theorem leaves this case out.</p>
            </>
          ) : (
            <>
              <p className="big">
                {n} · {n - 1} = {n * (n - 1)} pairs for {order(g) - 1} elements.
              </p>
              <p>
                {n * (n - 1) > order(g) - 1 ? `So some product occurs at least ${Math.ceil((n * (n - 1)) / (order(g) - 1))} times, and as many elements commute with it.` : "They need not crowd, and the count promises nothing beyond what is clear."}
              </p>
              <p>
                The theorem promises a centraliser of index less than 2 · {m}² = {bound}. Here {g.names[best]} has one of index {index}.
              </p>
            </>
          )}
          {(at === 0 || at === 3) && <p className="lab">{LETTERS}</p>}
        </div>
      </div>
    </>
  );
}

export default function OwnPairs({ show = "ways" }: { show?: "ways" | "bound" }) {
  return show === "ways" ? <Ways /> : <Bound />;
}
