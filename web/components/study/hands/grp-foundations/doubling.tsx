"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { S3, bits, generated, leaves, residues, size, type Group } from "./groups";
import { union } from "./lattice";
import { Chips } from "./parts";
import { beside } from "./said";

const GROUPS: { g: Group; name: string; sum?: boolean }[] = [
  { g: bits(4), name: "rows of four zeros and ones", sum: true },
  { g: S3, name: "the permutations of 1, 2, 3" },
  { g: residues(12), name: "the clock with 12 hours", sum: true },
];
const START = { h: [0], fresh: [] as number[], sizes: [1], said: "" };

/** Begin with e alone, and take one new element after the other: does the subgroup double? */
export default function Doubling() {
  const [which, choose] = useState(0);
  const [{ h, fresh, sizes, said }, put] = useState(START);
  const { g, sum } = GROUPS[which];
  const n = (i: number) => g.names[i];
  const take = (a: number) => {
    if (h.includes(a)) return;
    const half = h.map((x) => g.times(a, x));
    const both = union(h, half);
    const out = leaves(g, both, "ab");
    const next = generated(g, [...h, a]);
    const now = `${n(a)} is new.`;
    const times = out && (sum ? `${n(out.a)} + ${n(out.b)}` : beside(n(out.a), n(out.b)));
    put({
      h: next,
      fresh: next.filter((x) => !h.includes(x)),
      sizes: [...sizes, next.length],
      said: out
        ? `${now} With it come its products with the old elements, which makes ${both.length}. But they are not closed: ${times} = ${n(out.out)} is missing. In the end there are ${next.length} elements, ${next.length / h.length} times as many as before.`
        : `${now} It brings its products with the old elements, just as many as there were, and all together are closed. So the subgroup has doubled.`,
    });
  };
  const all = h.length === size(g);
  return (
    <>
      <Choose
        names={GROUPS.map((x) => x.name)}
        at={which}
        on={(i) => {
          choose(i);
          put(START);
        }}
        label="Which group"
      />
      <p>{all ? "Nothing is left outside." : `Touch an element outside the subgroup, to take it in.`}</p>
      <Chips names={g.names} look={(i) => (fresh.includes(i) ? "soft" : h.includes(i) ? "on" : undefined)} on={take} label="The elements of the group" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {sizes.length === 1 ? "1 element" : sizes.join(", ")}
          {all ? ", and this is the whole group." : ""}
        </p>
        <p>{said || `The subgroup contains only ${n(0)}. How large can it become, step by step?`}</p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn" disabled={sizes.length === 1} onClick={() => put(START)}>
          Begin again
        </button>
      </p>
    </>
  );
}
