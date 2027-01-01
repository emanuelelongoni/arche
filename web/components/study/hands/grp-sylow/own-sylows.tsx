"use client";

import { kept } from "../kit";
import { Boxes, Pick, count, listed } from "../grp-shared/board";
import { alternating, dihedral, meet, order, symmetric } from "../grp-shared/groups";
import { fullPower, orbitsOf, primesOf, sylows } from "./sylow";

const GROUPS = [symmetric(4, "S₄"), alternating(4, "A₄"), alternating(5, "A₅"), dihedral(10, "D₁₀"), dihedral(6, "D₆")];
const own = kept<{ g: number | null; p: number; at: number }>({ g: null, p: 2, at: 0 });
type Show = "alone" | "meet" | "overlap";
const START: Record<Show, { g: number; p: number }> = { alone: { g: 2, p: 3 }, meet: { g: 2, p: 2 }, overlap: { g: 0, p: 2 } };
const FIRST: Record<Show, string> = {
  alone: "These are all Sylow subgroups for one prime. Press the head of one, and it moves the others by conjugation.",
  meet: "All Sylow subgroups for one prime again. Press the head of one, S, and see how much of it lies in the others.",
  overlap: "All Sylow subgroups for one prime. Green are the elements that lie in more than one of them.",
};

/** All Sylow subgroups for one prime: how one of them moves the others, and what they have in common. */
export default function OwnSylows({ show = "alone" }: { show?: Show }) {
  const mineNow = own.use();
  const { g: which, p, at } = mineNow.g === null ? { ...START[show], at: 0 } : { ...mineNow, g: mineNow.g };
  const g = GROUPS[which];
  const ps = primesOf(order(g));
  const all = sylows(g, p);
  const s = all[at];
  const go = orbitsOf(g, all, s);
  const sizes = go.map((o) => o.length).sort((a, b) => a - b);
  const mine = (i: number) => go.find((o) => o.includes(i))!.length;
  const others = all.map((_, i) => i).filter((i) => i !== at);
  const common = [...new Set(others.map((i) => meet(all[i], s).length))].sort((a, b) => a - b);
  const held = all.flat().filter((x) => x);
  const really = new Set(held).size;
  const once = fullPower(order(g), p) === p;
  const least = s.length / Math.max(...common);
  return (
    <>
      <p>{FIRST[show]}</p>
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={which} on={(i) => own.set({ g: i, p: 2, at: 0 })} label="Which group" />
      <Pick what="The prime" names={ps} at={ps.indexOf(p)} on={(i) => own.set({ g: which, p: ps[i], at: 0 })} label="Which prime" />
      <div className="duo duo--top">
        <Boxes
          g={g}
          sets={all}
          label="The Sylow subgroups"
          head={(i) => (show === "overlap" ? `${all[i].filter((x) => x && held.filter((y) => y === x).length > 1).length} shared` : i === at ? "S stays" : `in an orbit of ${mine(i)}`)}
          tone={(i) => (show !== "overlap" && i === at ? "on" : undefined)}
          mark={(x) => (show === "overlap" ? (!x ? "pale" : held.filter((y) => y === x).length > 1 ? "on" : undefined) : show === "meet" && x && s.includes(x) ? "on" : undefined)}
          onBox={show === "overlap" ? undefined : (i) => own.set({ g: which, p, at: i })}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "overlap" ? (
            <>
              <p className="big">
                {all.length} · {s.length - 1} = {held.length}. {really === held.length ? "And so many there are." : `But there are only ${really}.`}
              </p>
              <p>
                {all.length === 1
                  ? "There is one subgroup, and nothing to overlap with."
                  : once
                    ? `${p} divides ${order(g)} only once. Two different subgroups of prime order have only e in common, so nothing is counted twice.`
                    : really === held.length
                      ? `Here no element is counted twice, although the order ${s.length} of the subgroups is not a prime. That is luck, and the number alone did not promise it.`
                      : `The formula counts the shared elements again and again. ${s.length} is not a prime, and then two different subgroups may share more than e.`}
              </p>
            </>
          ) : all.length === 1 ? (
            <>
              <p className="big">S is the only one.</p>
              <p>So it is normal, and there is nothing else to move.</p>
            </>
          ) : (
            <>
              <p className="big">
                {all.length} = {sizes.join(" + ")}
              </p>
              {show === "alone" ? (
                <>
                  <p>
                    S has {s.length} elements. It stays itself, and the others go round in {go.length === 2 ? "one orbit" : `${go.length - 1} orbits`} whose {go.length === 2 ? "size" : "sizes"} {p} divides. So {all.length} is 1 modulo {p}.
                  </p>
                  <p>Press another one. Then that one stays, and S moves.</p>
                </>
              ) : (
                <>
                  <p>
                    With {others.length === 1 ? "the other one" : "each other one"} S has {listed(common).replace(" and ", " or ")} {common.length === 1 && common[0] === 1 ? "element" : "elements"} in common. So the {go.length === 2 ? "orbit has" : "orbits have"} {listed([...new Set(sizes.slice(1))])} {go.length === 2 ? "members" : "members each"}, that is {listed(common.map((c) => `${s.length}/${c}`))}.
                  </p>
                  <p>
                    {least > p ? `So ${all.length} is 1 not only modulo ${p}, but modulo ${least}.` : `So we learn only that ${all.length} is 1 modulo ${p}.${fullPower(all.length - 1, p) > p ? ` It is also 1 modulo ${fullPower(all.length - 1, p)}, but the orbits are not the reason.` : ""}`}
                  </p>
                </>
              )}
            </>
          )}
          {which > 2 && <p className="lab">{`In ${g.name} the smallest turn is r, and s is a reflection.`}</p>}
        </div>
      </div>
    </>
  );
}
