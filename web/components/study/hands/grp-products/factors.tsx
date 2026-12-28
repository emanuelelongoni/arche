"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { D4, D6, Q8, S3, at, clock, generated, isNormal, meet, products, size, subgroups, touch, type Group } from "../grp-cosets/groups";
import { C, direct } from "./builds";
import { El, PickSet } from "../grp-cosets/parts";
import { beside, count, list, tight } from "../grp-cosets/said";
import { Raised } from "../grp-cosets/raised";

const by = (g: Group, n: string) => generated(g, n.split(",").map((x) => at(g, x)));
const GIVEN: { g: Group; name: string; h: number[]; k: number[] }[] = [
  { g: D6, name: "symmetries of a hexagon", h: by(D6, "r²,s"), k: by(D6, "r³") },
  { g: D4, name: "symmetries of a square", h: by(D4, "r"), k: by(D4, "s") },
  { g: clock(12), name: "clock with 12 hours", h: [0, 2, 4, 6, 8, 10], k: [0, 3, 6, 9] },
  { g: Q8, name: "±1, ±i, ±j, ±k", h: by(Q8, "i"), k: by(Q8, "j") },
  { g: S3, name: "permutations of 1, 2, 3", h: by(S3, "(1 2 3)"), k: by(S3, "(1 2)") },
  { g: direct(C(2), C(4)), name: "C₂ × C₄", h: [0, 1], k: [0, 2, 4, 6] },
];
const own = kept({ which: 0, h: GIVEN[0].h, k: GIVEN[0].k });
/** In how many ways the group is a direct product of two subgroups, both smaller than the group. */
const ways = GIVEN.map(({ g }) => {
  const all = subgroups(g).filter((h) => isNormal(g, h) && h.length > 1);
  return all.flatMap((h, i) => all.slice(i + 1).filter((k) => h.length * k.length === size(g) && meet(h, k).length === 1)).length;
});

/** Two subgroups H and K chosen by the reader, all products hk, and the three wishes: products are respected, everything is reached, nothing is reached twice. */
export default function Factors() {
  const { which, h, k } = own.use();
  const { g } = GIVEN[which];
  const n = (x: number) => g.names[x];
  const hk = products(g, h, k);
  const apart = h.flatMap((a) => k.map((b) => [a, b])).find(([a, b]) => g.t[a][b] !== g.t[b][a]);
  const both = meet(h, k).filter((x) => x);
  const missed = size(g) - hk.length;
  const good = !apart && !missed && !both.length;
  const throws_ = [
    { name: "H", s: h },
    { name: "K", s: k },
  ].filter(({ s }) => !isNormal(g, s));
  return (
    <Raised>
      <Choose names={GIVEN.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, h: GIVEN[i].h, k: GIVEN[i].k })} label="Which group" />
      <PickSet g={g} name="H" set={h} look="on" on={(x) => own.set({ h: touch(g, h, x) })} />
      <PickSet g={g} name="K" set={k} look="warm" on={(x) => own.set({ k: touch(g, k, x) })} />
      <p className="lab">Touch an element from outside to take it in, with all that is then generated. Touch one inside to begin again with it.</p>
      <div className="duo">
        <div className="ctable" role="img" aria-label={`All products hk: ${count(hk.length, "element")}`} style={{ "--n": k.length } as CSSProperties}>
          <i>h \ k</i>
          {k.map((b) => (
            <i key={b}>{tight(g, b)}</i>
          ))}
          {h.map((a) => [
            <i key={`h${a}`}>{tight(g, a)}</i>,
            ...k.map((b) => <El key={`${a},${b}`} g={g} x={g.t[a][b]} look={g.t[a][b] !== g.t[b][a] ? "out" : "soft"} />),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p className="big">{good ? "The group is the direct product of H and K." : "This is not a direct product."}</p>
          <p>{apart ? `H and K do not commute: ${beside(g, ...apart)} = ${n(g.t[apart[0]][apart[1]])}, but ${beside(g, apart[1], apart[0])} = ${n(g.t[apart[1]][apart[0]])}. Such products are only outlined.` : "Every element of H commutes with every one of K."}</p>
          <p>
            {missed ? `${count(missed, "element")} ${missed === 1 ? "is" : "are"} not reached.` : "Every element is reached."} {both.length ? `${list(g, both, 4)} ${both.length === 1 ? "lies" : "lie"} in both, so each product has ${both.length + 1} names.` : "None is reached twice."}
          </p>
          <p>{throws_.length ? `${throws_.length === 2 ? "Neither H nor K is" : `${throws_[0].name} is not`} normal.` : "Both are normal."}</p>
          <p>{ways[which] ? `This group is the direct product of two smaller subgroups in ${ways[which] === 1 ? "one way" : `${ways[which]} ways`}.` : "You may try all subgroups: this group is not the direct product of two smaller ones."}</p>
        </div>
      </div>
    </Raised>
  );
}
