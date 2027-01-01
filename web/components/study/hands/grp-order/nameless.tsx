"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, Q8, S3, pairs, residues, type Group } from "../grp-foundations/groups";
import { drawn, join, meet, samePattern } from "../grp-foundations/lattice";
import { SubgroupDrawing } from "../grp-foundations/subgroup-drawing";

const of = (g: Group, name: string) => ({ g, name });
/** Groups with the same drawing stand together. The first one is drawn, and the others only lend their orders. */
const DRAWINGS = [
  [of(residues(12), "the residues modulo 12"), of(residues(18), "the residues modulo 18")],
  [of(S3, "S₃, the permutations of three things"), of(pairs(residues(3), residues(3)), "C₃ × C₃, the pairs of residues modulo 3")],
  [of(residues(8), "the residues modulo 8"), of(residues(27), "the residues modulo 27")],
  [of(residues(30), "the residues modulo 30"), of(residues(42), "the residues modulo 42")],
  [of(D4, "the symmetries of a square")],
  [of(Q8, "the quaternions ±1, ±i, ±j, ±k")],
].map((all) => {
  const d = drawn(all[0].g);
  return { g: all[0].g, d, all: all.map((x) => ({ ...x, orders: samePattern(all[0].g, x.g)!.map((j) => drawn(x.g).all[j].length) })) };
});

/** A drawing of subgroups without names. Intersection and join can be read from it, the orders cannot. */
export default function Nameless() {
  const [{ which, h, k, next, shown }, put] = useState({ which: 0, h: 1, k: 2, next: "h" as "h" | "k", shown: -1 });
  const { g, d, all } = DRAWINGS[which];
  const at = (s: number[]) => d.all.findIndex((x) => String(x) === String(s));
  const [m, j] = [at(meet(d.all[h], d.all[k])), at(join(g, d.all[h], d.all[k]))];
  const top = d.all.length - 1;
  const between = d.all.filter((s, i) => i !== h && i !== k && d.all[m === h ? h : k].every((x) => s.includes(x)) && s.every((x) => d.all[m === h ? k : h].includes(x))).length;
  const name = (i: number) => (i === 0 ? "the lowest dot" : i === top ? "the highest dot" : i === h ? "H itself" : i === k ? "K itself" : "a framed dot");
  return (
    <>
      <Choose names={DRAWINGS.map((_, i) => `drawing ${i + 1}`)} at={which} on={(i) => put({ which: i, h: 1, k: Math.min(2, DRAWINGS[i].d.all.length - 1), next: "h", shown: -1 })} label="Which drawing" />
      <p>
        Each dot is a subgroup. Touch two of them, first <b className="subs__h">H</b> and then <b className="subs__k">K</b>.
      </p>
      <div className="duo">
        <SubgroupDrawing d={d} name={(i) => `Subgroup number ${i + 1} of ${top + 1}`} text={(i) => (shown < 0 ? "" : all[shown].orders[i])} left={(i) => (i === h ? "H" : "")} right={(i) => (i === k ? "K" : "")} mark={(i) => i === m || i === j} look={(i) => (i === m || i === j ? "soft" : undefined)} pick={(i) => put(next === "h" ? { which, h: i, k, next: "k", shown } : { which, h, k: i, next: "h", shown })} />
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <p className="big">{h === k ? "H and K are the same." : m === h ? "H lies in K." : m === k ? "K lies in H." : "Neither lies in the other."}</p>
            <p>
              The intersection is {name(m)}, the join is {name(j)}. {m !== h && m !== k ? "To find them one only has to follow the lines." : h !== k && (between ? "Something lies between them." : "Nothing lies between them.")}
            </p>
            <p>
              {shown < 0
                ? "Which group is it? Decide before you look."
                : `Now you see ${all[shown].name}, with the orders of the subgroups. ${all.length > 1 ? `The same drawing belongs to ${all[1 - shown].name}.` : ""}`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => put({ which, h, k, next, shown: shown + 1 < all.length ? shown + 1 : -1 })}>
              {shown < 0 ? "Show a group" : shown + 1 < all.length ? "Show another group" : "Hide it again"}
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
