"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { D4, S3, S4, all, at, generated, leftCosets, meet, order, size, touch, type Group } from "./groups";
import { El, Pieces } from "./parts";
import { count, list } from "./said";
import { Raised } from "./raised";

const EVEN = all(S4).filter((x) => S4.lists[x].flatMap((v, i, l) => l.slice(i + 1).filter((w) => w < v)).length % 2 === 0);
const GIVEN: { g: Group; name: string; H: number[]; k: number[]; so: string }[] = [
  { g: S4, name: "even permutations of four things", H: EVEN, k: generated(S4, [at(S4, "(1 2 3 4)")]), so: "A₄ in S₄" },
  { g: D4, name: "rotations of a square", H: [0, 1, 2, 3], k: [0, 4], so: "the rotations among the symmetries" },
  { g: S4, name: "index three: the symmetries of a square", H: generated(S4, [at(S4, "(1 2 3 4)"), at(S4, "(1 3)")]), k: generated(S4, [at(S4, "(1 2)")]), so: "D in S₄" },
  { g: S3, name: "index three: e and (1 2)", H: generated(S3, [at(S3, "(1 2)")]), k: generated(S3, [at(S3, "(1 3)")]), so: "in S₃" },
];
const own = kept({ at: 0, k: GIVEN[0].k });

/** A subgroup K that the reader builds, and how it is divided among the cosets of H: by index two half or all, by index three anything. */
export default function Half() {
  const { at: which, k } = own.use();
  const { g, H } = GIVEN[which];
  const index = size(g) / H.length;
  const both = meet(H, k);
  const cosets = leftCosets(g, H);
  const parts = cosets.map((p) => meet(p, k).length);
  const met = parts.filter(Boolean).length;
  const inner = k.length / both.length;
  return (
    <Raised>
      <Choose names={GIVEN.map((q) => q.name)} at={which} on={(i) => own.set({ at: i, k: GIVEN[i].k })} label="A group and a subgroup H" />
      <div className="duo">
        <Pieces all={cosets} label="The group, cut into cosets of H" under="The first frame is H, the others are its cosets. The green elements are K. An element that you touch comes in with all that it generates. One that is in begins a new subgroup.">
          {(y) => <El key={y} g={g} x={y} look={k.includes(y) ? "on" : undefined} pressed={k.includes(y)} on={() => own.set({ k: touch(g, k, y) })} />}
        </Pieces>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">
            {k.length === 1 ? "Your K is only the identity, and lies in H." : inner === 1 ? `${k.length === 2 ? "Both" : `All ${k.length}`} elements of your K lie in H.` : inner === 2 ? `Half of your K lies in H: ${both.length} of ${k.length}.` : inner === 3 ? `A third of your K lies in H: ${both.length} of ${k.length}.` : `${both.length} of ${k.length} lie in H.`}
          </p>
          <p>
            {index === 2
              ? inner === 1
                ? "There is no odd element in it. Touch one from the other frame, and see how many come in."
                : `With one odd element there are as many odd ones as even ones. K ∩ H = {${list(g, both)}} has index 2 in K.`
              : met === 1
                ? "Touch an element from another frame."
                : inner === 2 && met === 2
                  ? `Here H has index 3, and yet K ∩ H has index 2 in K. K meets only ${count(met, "coset")} of H, and the third one not at all.`
                  : `K meets ${met === 3 ? "all three cosets" : `${count(met, "coset")}`} of H, with ${parts.filter(Boolean).join(", ")} elements.`}
          </p>
          {index === 2 && inner === 1 && k.length > 1 && k.length % 2 === 1 && <p>K has {k.length} elements, an odd number, so a half was not possible. {k.some((x) => order(g, x) === 3) && "Every element of odd order is even."}</p>}
        </div>
      </div>
    </Raised>
  );
}
