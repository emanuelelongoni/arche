"use client";

import { Boxes, Pick, listed } from "../grp-shared/board";
import { kept } from "../kit";
import { type Group, type Subset, alternating, cyclic, dihedral, families, inside, normaliser, order, quaternions, subName, subgroups, symmetric } from "../grp-shared/groups";
import { primesOf, sylows } from "./sylow";

const GROUPS = [symmetric(4, "S₄"), dihedral(4, "D₄"), alternating(4, "A₄"), dihedral(6, "D₆"), quaternions(), cyclic(12, "C₁₂")];
const KINDS = GROUPS.map(families);
/** H, its normaliser, the normaliser of this, and so on, until nothing new comes. */
export function climb(g: Group, h: Subset): Subset[] {
  const up = normaliser(g, h);
  return up.length === h.length ? [h] : [h, ...climb(g, up)];
}
const own = kept({ g: 0, h: 1 });

/** From a subgroup to its normaliser, and on. `all` says what this means for the whole group. */
export default function Climb({ show = "one" }: { show?: "one" | "all" }) {
  const { g: at, h: which } = own.use();
  const g = GROUPS[at];
  const steps = climb(g, KINDS[at][which]);
  const top = steps.at(-1)!;
  const whole = top.length === order(g);
  const all = subgroups(g);
  const arrive = all.filter((h) => climb(g, h).at(-1)!.length === order(g)).length;
  const above = primesOf(order(g)).filter((p) => sylows(g, p).some((s) => inside(normaliser(g, s), steps[0])));
  const nilpotent = primesOf(order(g)).filter((p) => sylows(g, p).length > 1);
  return (
    <>
      <p>Choose a subgroup H, and climb: from a subgroup to its normaliser, and to the normaliser of this one, as long as something new comes.</p>
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={at} on={(i) => own.set({ g: i, h: 1 })} label="Which group" />
      <Pick what="H is" names={KINDS[at].map((x) => subName(g, x))} at={which} on={(i) => own.set({ h: i })} label="Which subgroup" />
      <div className="duo duo--top">
        <Boxes g={g} sets={steps.map((s, i) => (i ? s.filter((x) => !steps[i - 1].includes(x)) : s))} label="The steps" head={(i) => (i ? `new in step ${i}` : "H")} tone={(i) => (i === steps.length - 1 ? "on" : undefined)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {steps.length === 1 ? (whole ? "H is the whole group." : "H is its own normaliser.") : steps.map((s) => s.length).join(" → ")}
          </p>
          <p>
            {steps.length === 1 ? (whole ? "There is nothing above it." : `The climb ends where it began, with ${top.length} of ${order(g)} elements.`) : whole ? "The climb reaches the whole group." : `The climb ends at ${subName(g, top)}, with ${top.length} of ${order(g)} elements. This group is its own normaliser.`}
          </p>
          {show === "one" ? (
            <p>
              {above.length && !whole ? `H contains the normaliser of a Sylow subgroup, for the ${above.length > 1 ? "primes" : "prime"} ${listed(above)}. So it had to stop at once.` : !whole && steps.length === 1 ? "H contains the normaliser of no Sylow subgroup, and still it stops. The theorem gives a reason, not the only one." : whole && steps.length === 1 ? "" : "H does not contain the normaliser of a Sylow subgroup, and the theorem says nothing about the first step."}
            </p>
          ) : (
            <p>
              {arrive === all.length ? `So it is for every one of the ${all.length} subgroups. This group is nilpotent: it is the product of its Sylow subgroups.` : `From ${arrive} of the ${all.length} subgroups one arrives at the top, and from the others not. For the ${nilpotent.length > 1 ? "primes" : "prime"} ${listed(nilpotent)} the Sylow subgroups are not normal.`}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
