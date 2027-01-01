"use client";

import { kept } from "../kit";
import { Boxes, Pick, count, listed } from "../grp-shared/board";
import { alternating, dihedral, families, isNormal, leftCosets, meet, mul, order, sorted, subName, symmetric } from "../grp-shared/groups";
import { different, fullPower, primesOf, sylows, sylowsIn } from "./sylow";

const GROUPS = [symmetric(4, "S₄"), alternating(4, "A₄"), dihedral(6, "D₆"), alternating(5, "A₅")];
const KINDS = GROUPS.map(families);
const NORMAL = GROUPS.map((g, i) => KINDS[i].filter((h) => isNormal(g, h)));
const own = kept({ g: 0, p: 2, h: 1, n: 2 });
const D6 = "In D₆ the turn by a sixth is r, and s is a reflection.";

function Which() {
  const { g: at, p } = own.use();
  const ps = primesOf(order(GROUPS[at]));
  return (
    <>
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={at} on={(i) => own.set({ g: i, p: 2, h: 1, n: Math.min(1, NORMAL[i].length - 1) })} label="Which group" />
      <Pick what="The prime" names={ps.map((x) => x)} at={ps.indexOf(p)} on={(i) => own.set({ p: ps[i] })} label="Which prime" />
    </>
  );
}

/** One Sylow subgroup, cut and divided by a normal subgroup. */
function Normal() {
  const { g: at, p, n: which } = own.use();
  const g = GROUPS[at];
  const n = NORMAL[at][which];
  const all = sylows(g, p);
  const s = all[0];
  const common = meet(s, n);
  const image = s.length / common.length;
  const boxes = leftCosets(g, common).filter((c) => c.every((x) => s.includes(x)));
  const inN = different(all.map((r) => meet(r, n))).length;
  const inQ = different(all.map((r) => sorted(r.flatMap((x) => n.map((y) => mul(g, x, y)))))).length;
  const q = order(g) / n.length;
  return (
    <>
      <p>Choose a normal subgroup N. The boxes hold S, one of the Sylow subgroups, and green is what S has in common with N.</p>
      <Which />
      <Pick what="N is" names={NORMAL[at].map((x) => subName(g, x))} at={which} on={(i) => own.set({ n: i })} label="Which normal subgroup" />
      <div className="duo duo--top">
        <Boxes g={g} sets={boxes} label="A Sylow subgroup S" head={(i) => (i ? "one element of the image" : "S ∩ N")} mark={(x) => (n.includes(x) ? "on" : undefined)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {s.length} = {common.length} · {image}
          </p>
          <p>
            S ∩ N has {count(common.length, "element")}, the full power of {p} in {n.length}. The image of S has {image}, the full power of {p} in {q}, the order of {g.name}/N.
          </p>
          <p>
            There {all.length === 1 ? "is" : "are"} {count(all.length, "Sylow subgroup")} in {g.name}, {inN} in N and {inQ} in the quotient. {inN} and {inQ} divide {all.length}.
          </p>
          {n.length === 1 && <p>Here N is trivial, and nothing is cut off.</p>}
          {q === 1 && <p>Here N is everything, and nothing is left over.</p>}
          {at === 2 && <p className="lab">{D6}</p>}
        </div>
      </div>
    </>
  );
}

/** Any subgroup, and what it has in common with each of the Sylow subgroups. */
function Any() {
  const { g: at, p, h: which } = own.use();
  const g = GROUPS[at];
  const h = KINDS[at][which];
  const all = sylows(g, p);
  const full = fullPower(h.length, p);
  const good = all.map((s) => meet(s, h).length === full);
  const fit = good.filter(Boolean).length;
  const mine = sylowsIn(g, h, p).length;
  return (
    <>
      <p>Now H is any subgroup. The boxes are all Sylow subgroups for your prime, and green is what they have in common with H.</p>
      <Which />
      <Pick what="H is" names={KINDS[at].map((x) => subName(g, x))} at={which} on={(i) => own.set({ h: i })} label="Which subgroup" />
      <div className="duo duo--top">
        <Boxes g={g} sets={all} label="The Sylow subgroups" head={(i) => `${meet(all[i], h).length} in H`} tone={(i) => (good[i] ? "on" : "pale")} mark={(x) => (h.includes(x) ? "on" : undefined)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{full === 1 ? `${p} does not divide the order of H.` : fit === all.length ? "Every one fits." : `${fit} of ${all.length} fit.`}</p>
          <p>
            {full === 1
              ? `The order is ${h.length}. So the only Sylow subgroup of H for this prime is {e}, and any S meets H in just that.`
              : `H has ${h.length} elements, and the full power of ${p} in this is ${full}. ${fit === all.length ? (isNormal(g, h) ? "H is normal, and then it has to be so." : "H is not normal, and still it is so.") : `The others meet H in too little: ${listed([...new Set(all.map((s) => meet(s, h).length).filter((k) => k !== full))])}.`}`}
          </p>
          <p>
            H has {count(mine, "Sylow subgroup")} for {p}, and {g.name} has {all.length}. {all.length % mine ? `${mine} is not larger than ${all.length}, but it does not divide it.` : ""}
          </p>
          {at === 2 && <p className="lab">{D6}</p>}
        </div>
      </div>
    </>
  );
}

export default function OwnCut({ show = "normal" }: { show?: "normal" | "any" }) {
  return show === "normal" ? <Normal /> : <Any />;
}
