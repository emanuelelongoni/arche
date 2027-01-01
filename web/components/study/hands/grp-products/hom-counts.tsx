"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { C, direct, homs, kernel } from "./builds";
import { D4, Q8, S3, clock, size, type Group } from "../grp-cosets/groups";
import { and, count } from "../grp-cosets/said";
import "./hom-counts.css";

const V = direct(C(2), C(2));
/** The groups L from which one looks. */
const FROM: { l: Group; name: string }[] = [
  { l: C(2), name: "C₂" },
  { l: C(3), name: "C₃" },
  { l: C(4), name: "C₄" },
  { l: V, name: "C₂ × C₂" },
  { l: C(6), name: "C₆" },
  { l: S3, name: "S₃" },
  { l: Q8, name: "Q₈" },
  { l: D4, name: "D₄" },
];
const PAIRS: { a: Group; b: Group; names: [string, string] }[] = [
  { a: clock(6), b: S3, names: ["C₆", "S₃"] },
  { a: D4, b: Q8, names: ["D₄", "Q₈"] },
  { a: direct(C(4), C(2)), b: D4, names: ["C₄ × C₂", "D₄"] },
  { a: direct(C(4), C(4)), b: direct(Q8, C(2)), names: ["C₄ × C₄", "Q₈ × C₂"] },
  { a: direct(C(2), C(3)), b: clock(6), names: ["C₂ × C₃", "C₆"] },
];
const known = new Map<string, number[]>();
/** The sizes of the kernels of all homomorphisms from the i-th L into one of the groups of a pair. */
function sizes(i: number, pair: number, side: 0 | 1): number[] {
  const key = `${i},${pair},${side}`;
  if (!known.has(key)) known.set(key, homs(FROM[i].l, side ? PAIRS[pair].b : PAIRS[pair].a).map((f) => kernel(f).length));
  return known.get(key)!;
}
const own = kept({ pair: 0, from: 5 });

/** Two groups, compared by the numbers of homomorphisms into them, and these sorted by the size of the kernel. */
export default function HomCounts() {
  const { pair, from } = own.use();
  const { a, names } = PAIRS[pair];
  const now = [sizes(from, pair, 0), sizes(from, pair, 1)];
  const differ = FROM.filter((_, i) => sizes(i, pair, 0).length !== sizes(i, pair, 1).length).map((f) => f.name);
  const sort = (s: number[]) => [...new Set(s)].sort((x, y) => x - y).map((k) => [k, s.filter((v) => v === k).length]);
  const said = (s: number[]) => and(sort(s).map(([k, n]) => (k === size(FROM[from].l) ? "the trivial one" : k === 1 ? `${n} injective` : `${n} with a kernel of ${k} elements`)));
  return (
    <>
      <Choose names={PAIRS.map((p) => p.names.join(" and "))} at={pair} on={(pair) => own.set({ pair })} label="The two groups that are compared" />
      <div className="homs" role="group" aria-label="The group L">
        <i>L</i>
        <i>into {names[0]}</i>
        <i>into {names[1]}</i>
        {FROM.map((f, i) => {
          const [x, y] = [sizes(i, pair, 0).length, sizes(i, pair, 1).length];
          return (
            <button key={f.name} type="button" aria-pressed={i === from} data-differ={x !== y || undefined} onClick={() => own.set({ from: i })}>
              <b>{f.name}</b>
              <span>{x}</span>
              <span>{y}</span>
            </button>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as CSSProperties}>
        <p className="big">
          From {FROM[from].name}: {now[0].length} into {names[0]}, {now[1].length} into {names[1]}.
        </p>
        <p>
          Into {names[0]}: {said(now[0])}. Into {names[1]}: {said(now[1])}.
        </p>
        <p>
          {differ.length
            ? `${count(differ.length, "row")} ${differ.length === 1 ? "tells" : "tell"} the two groups apart: ${and(differ)}.`
            : `No row tells them apart, and none ever will. The two groups with ${size(a)} elements are isomorphic.`}
          {pair === 3 ? " The cyclic groups in the table do not see any difference." : ""}
        </p>
      </div>
    </>
  );
}
