"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count, list } from "../grp-permutations/draw";
import { order, upTo } from "../grp-permutations/perm";
import { affine, classOf, stays } from "./few";
import "./few.css";

const GIVEN = [
  { name: "modulo 5, all factors but 0", p: 5, H: [1, 2, 3, 4] },
  { name: "modulo 7, factors 1, 2, 4", p: 7, H: [1, 2, 4] },
  { name: "modulo 7, factors 1, 6", p: 7, H: [1, 6] },
  { name: "modulo 7, all factors but 0", p: 7, H: [1, 2, 3, 4, 5, 6] },
];
const rule = (c: number, k: number) => `${c === 1 ? "" : c}x${k ? ` + ${k}` : ""}`;

/** The maps x ↦ cx + k as a table. The reader presses one, and its class lights up. */
export default function Shifts() {
  const [{ which, c, k }, set] = useState({ which: 1, c: 1, k: 1 });
  const { p, H } = GIVEN[which];
  const its = classOf(p, H, c, k);
  const shifts = (p - 1) / H.length;
  const sizes = [1, ...upTo(shifts).map(() => H.length), ...H.slice(1).map(() => p)];
  const back = p - k;
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={which} on={(i) => set({ which: i, c: 1, k: 1 })} label="Which maps" />
      <div className="duo">
        <div className="shifts" style={{ "--n": p } as React.CSSProperties}>
          <span className="lab">c \ k</span>
          {upTo(p).map((x) => (
            <span key={x}>{x}</span>
          ))}
          {H.map((h) => [
            <span key={h}>{h}</span>,
            ...upTo(p).map((x) => (
              <button key={`${h} ${x}`} type="button" aria-label={`The map x to ${rule(h, x)}`} aria-pressed={h === c && x === k} data-with={its.some(([a, b]) => a === h && b === x) || undefined} data-now={(h === c && x === k) || undefined} onClick={() => set({ which, c: h, k: x })}>
                {h === 1 ? (x ? "–" : "all") : stays(p, h, x)}
              </button>
            )),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="lab">In each cell: the only point that stays, “all” or “–” for none</p>
          <p className="big">
            x ↦ {rule(c, k)}, in a class of {its.length}.
          </p>
          <p>
            {c > 1
              ? `It leaves ${stays(p, c, k)} in its place and has order ${order(affine(p, c, k))}. The shifts carry ${stays(p, c, k)} to every other point, and for each point there is one map with the factor ${c} that leaves it in its place. So the class is the whole row.`
              : !k
                ? "The identity is conjugate only to itself."
                : `It moves every point. Conjugation by a map with the factor c turns the shift by ${k} into the shift by c · ${k}. This gives the shifts by ${list(its.map(([, b]) => b))}. ${its.some(([, b]) => b === back) ? `So it is conjugate to its inverse, the shift ${back}.` : `Its inverse, the shift ${back}, is not among them.`}`}
          </p>
          <p>
            {p * H.length} = {sizes.join(" + ")}, {count(sizes.length, "class", "classes")}.
          </p>
        </div>
      </div>
    </>
  );
}
