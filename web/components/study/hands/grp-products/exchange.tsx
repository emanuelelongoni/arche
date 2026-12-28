"use client";

import { useState, type CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { S3, all, clock, size, upTo, type Group } from "../grp-cosets/groups";
import { El, Pieces } from "../grp-cosets/parts";
import { beside, tight } from "../grp-cosets/said";
import { C, direct } from "./builds";
import { automorphisms, breaks, factorial } from "./twists";

const V: Group = { ...direct(C(2), C(2)), names: ["e", "a", "b", "ab"] };
const GIVEN: { g: Group; name: string }[] = [
  { g: V, name: "V" },
  { g: clock(3), name: "residues modulo 3" },
  { g: clock(4), name: "modulo 4" },
  { g: clock(5), name: "modulo 5" },
  { g: clock(6), name: "modulo 6" },
  { g: S3, name: "S₃" },
];
const every = GIVEN.map(({ g }) => automorphisms(g).length === factorial(size(g) - 1));
const own = kept({ which: 3, s: [0, 1, 2, 4, 3] });

/** A small group whose elements other than the identity change their places: is the rearrangement an automorphism? */
export default function Exchange() {
  const { which, s } = own.use();
  const [held, setHeld] = useState<number | null>(null);
  const { g } = GIVEN[which];
  const n = (x: number) => g.names[x];
  const fault = breaks(g, s);
  const still = s.every((x, i) => x === i);
  const press = (x: number) => {
    if (held === null) return setHeld(x);
    if (held !== x) own.set({ s: s.map((_, i) => s[i === held ? x : i === x ? held : i]) });
    setHeld(null);
  };
  const total = factorial(size(g) - 1);
  const says = (a: number, b: number) => `${beside(g, a, b)} = ${n(g.t[a][b])}`;
  return (
    <>
      <Choose
        names={GIVEN.map((q) => q.name)}
        at={which}
        on={(i) => {
          setHeld(null);
          own.set({ which: i, s: upTo(size(GIVEN[i].g)) });
        }}
        label="The group K"
      />
      <Pieces all={[all(g)]} label="The elements of K, and below each the one to which it goes" under={held === null ? "Below each element stands the one to which it goes. Touch two elements other than the first, and they exchange their images." : `Now touch the element that is to exchange its image with ${n(held)}.`}>
        {(x) => (
          <El key={x} g={g} x={x} look={x === 0 ? "soft" : s[x] !== x ? "on" : undefined} ring={x === held} pressed={x === held} under={tight(g, s[x])} label={`${n(x)} goes to ${n(s[x])}`} on={x ? () => press(x) : undefined} />
        )}
      </Pieces>
      <p className="hands__acts">
        <button type="button" className="btn" disabled={still} onClick={() => own.set({ s: all(g) })}>
          Put everything back
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as CSSProperties}>
        <p className="big">{still ? "Every element stays." : fault ? "This is not an automorphism." : "This is an automorphism."}</p>
        <p>
          {still
            ? "That is an automorphism, but not an interesting one."
            : fault
              ? `We have ${says(...fault)}. The images of the two are ${n(s[fault[0]])} and ${n(s[fault[1]])}, and ${says(s[fault[0]], s[fault[1]])}. But ${n(g.t[fault[0]][fault[1]])} goes to ${n(s[g.t[fault[0]][fault[1]]])}.`
              : "It respects every product, or sum."}
        </p>
        <p>
          {every[which] ? `All ${total} rearrangements that keep ${n(0)} are automorphisms.` : `There are ${total} rearrangements that keep ${n(0)}. Not all of them are automorphisms.`}
        </p>
      </div>
    </>
  );
}
