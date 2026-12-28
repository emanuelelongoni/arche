"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, S3, V4, residues, type Group } from "../grp-foundations/groups";
import { drawn, join, meet } from "../grp-foundations/lattice";
import { SubgroupDrawing } from "../grp-foundations/subgroup-drawing";
import { law } from "./law";

const GROUPS: { g: Group; name: string; start: number[] }[] = [
  { g: V4, name: "e, a, b, c", start: [3, 1, 2] },
  { g: residues(12), name: "clock with 12 hours", start: [3, 1, 2] },
  { g: residues(30), name: "clock with 30 hours", start: [3, 1, 2] },
  { g: S3, name: "permutations of 1, 2, 3", start: [4, 1, 2] },
  { g: D4, name: "symmetries of a square", start: [1, 2, 3] },
];
const ALL = GROUPS.map((x) => ({ ...x, d: drawn(x.g), counts: law(x.g) }));
const LETTERS = ["A", "B", "C"];

/** Three subgroups of the reader: does the intersection distribute over the join? */
export default function ThreeSubgroups() {
  const [{ which, at, next }, put] = useState({ which: 0, at: ALL[0].start, next: 0 });
  const { g, d, counts } = ALL[which];
  const [A, B, C] = at.map((i) => d.all[i]);
  const find = (s: number[]) => d.all.findIndex((x) => String(x) === String(s));
  const [left, right] = [find(meet(A, join(g, B, C))), find(join(g, meet(A, B), meet(A, C)))];
  const size = (i: number) => d.all[i].length;
  const holds = left === right;
  const lost = d.all[left].find((x) => !d.all[right].includes(x));
  const tag = (i: number) => LETTERS.filter((_, j) => at[j] === i).join(", ");
  return (
    <>
      <Choose names={ALL.map((x) => x.name)} at={which} on={(i) => put({ which: i, at: ALL[i].start, next: 0 })} label="Which group" />
      <p>
        Touch three subgroups, one after the other: <b>{LETTERS[next]}</b> comes next.
      </p>
      <div className="duo">
        <SubgroupDrawing d={d} name={(i) => `The subgroup ${d.all[i].map((x) => g.names[x]).join(", ")}`} text={size} right={tag} look={(i) => (i === left ? "soft" : i === right ? "on" : undefined)} mark={(i) => i === left || i === right} pick={(i) => put({ which, at: at.map((x, j) => (j === next ? i : x)), next: (next + 1) % 3 })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{holds ? "Here the law holds." : "Here the law fails."}</p>
          <p>
            B ∨ C has {size(find(join(g, B, C)))} elements, and A ∩ (B ∨ C) has {size(left)}{holds ? "" : " (the orange dot)"}.
            <br />
            A ∩ B has {meet(A, B).length}, A ∩ C has {meet(A, C).length}, and their join has {size(right)}{holds ? "" : " (the green dot)"}.
          </p>
          <p>{holds ? "Both sides are the framed dot." : `${g.names[lost!]} lies in A and is made from elements of B and C, but not from such that lie in A.`}</p>
          <p>{counts.good === counts.all ? `In this group the law holds for all ${counts.all} choices of A, B and C.` : `In this group it fails for ${counts.all - counts.good} of the ${counts.all} choices of A, B and C.`}</p>
        </div>
      </div>
    </>
  );
}
