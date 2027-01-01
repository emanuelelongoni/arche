"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, Q8, S3, residues, size } from "../grp-foundations/groups";
import { drawn, inside, isNormal, products } from "../grp-foundations/lattice";
import { count } from "../grp-foundations/said";
import { SubgroupDrawing } from "../grp-foundations/subgroup-drawing";

const GROUPS = [
  { g: D4, name: "symmetries of a square", N: "0,2", H: "0,4" },
  { g: residues(12), name: "clock with 12 hours", N: "0,4,8", H: "0,6" },
  { g: Q8, name: "quaternions", N: "0,4", H: "0,1,4,5" },
  { g: S3, name: "permutations of 1, 2, 3", N: "0,1,2", H: "0,3" },
].map((x) => {
  const d = drawn(x.g);
  const at = (s: string) => d.all.findIndex((h) => String(h) === s);
  return { ...x, d, N: at(x.N), H: at(x.H), normal: d.all.map((h) => isNormal(x.g, h)) };
});

/** The subgroups of G beside those of G/N. The reader chooses N and a subgroup H, and sees what is left of it. */
export default function QuotientDrawing() {
  const [{ which, N, H, next }, put] = useState({ which: 0, N: GROUPS[0].N, H: GROUPS[0].H, next: 1 });
  const { g, d, normal } = GROUPS[which];
  const over = (i: number) => inside(d.all[N], d.all[i]);
  const HN = products(g, d.all[H], d.all[N]);
  const to = d.all.findIndex((h) => String(h) === String(HN));
  const alike = d.all.filter((h) => String(products(g, h, d.all[N])) === String(HN)).length;
  const many = d.all.filter((_, i) => over(i)).length;
  const names = (i: number) => d.all[i].map((x) => g.names[x]).join(", ");
  const own = (i: number) => d.all[i].length / d.all[N].length;
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={which} on={(i) => put({ which: i, N: GROUPS[i].N, H: GROUPS[i].H, next: 1 })} label="The group G" />
      <Choose names={["Touch a normal subgroup for N", "Touch a subgroup for H"]} at={next} on={(i) => put({ which, N, H, next: i })} label="What to choose in the drawing" />
      <div className="duo duo--even">
        <div>
          <p className="lab">the subgroups of G; dark are those that contain N</p>
          <SubgroupDrawing d={d} name={(i) => `The subgroup ${names(i)}`} text={(i) => d.all[i].length} look={(i) => (over(i) ? "on" : next === 0 && !normal[i] ? "none" : undefined)} mark={(i) => i === to} left={(i) => (i === N ? "N" : "")} right={(i) => (i === H ? "H" : "")} pick={(i) => (next ? put({ which, N, H: i, next }) : normal[i] && put({ which, N: i, H, next }))} />
        </div>
        <div>
          <p className="lab">the subgroups of G/N, which has {count(size(g) / d.all[N].length, "element")}</p>
          <SubgroupDrawing d={d} name={(i) => `A subgroup with ${own(i)} elements`} text={own} only={over} look={(i) => (i === to ? "soft" : undefined)} mark={(i) => i === to} right={(i) => (i === to ? "HN/N" : "")} label={`The ${many} subgroups of the quotient`} />
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.4em", marginTop: "0.7em" } as React.CSSProperties}>
        <p>
          <b className="subs__h">N</b> = {names(N)}, and <b className="subs__k">H</b> = {names(H)}.
        </p>
        <p className="big">{over(H) ? "H contains N, and it is met again below." : `H does not contain N. Below only HN is seen, with ${HN.length} elements.`}</p>
        <p>{alike === 1 ? "No other subgroup looks like H from below." : `From below ${alike} subgroups look like this one: all that give ${HN.map((x) => g.names[x]).join(", ")} together with N.`}</p>
      </div>
    </>
  );
}
