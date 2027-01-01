"use client";

import { useState, type CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { S3, all, clock, cut, generated, products, size, touch, type Group } from "../grp-cosets/groups";
import { El } from "../grp-cosets/parts";
import { count, list, tight } from "../grp-cosets/said";
import { direct, traces } from "./builds";
import { Grid } from "./grid";

const GIVEN: { g: Group; h: Group; name: string; first: number[] }[] = [
  { g: clock(6), h: clock(9), name: "C₆ × C₉", first: [7] },
  { g: clock(4), h: clock(2), name: "C₄ × C₂", first: [5] },
  { g: S3, h: S3, name: "S₃ × S₃", first: [7, 28] },
  { g: S3, h: clock(4), name: "S₃ × C₄", first: [7, 4] },
  { g: clock(4), h: clock(4), name: "C₄ × C₄", first: [5] },
];
const pair = GIVEN.map(({ g, h }) => direct(g, h));
const own = kept({ which: 0, l: generated(pair[0], GIVEN[0].first) });

/** The elements of a group, with the cosets of A₀ in A beside each other, and what is not in A at the end. */
const arrange = (g: Group, a: number[], a0: number[]) => [...cut(g, (x) => products(g, [x], a0)).filter((c) => a.includes(c[0])).flat(), ...all(g).filter((x) => !a.includes(x))];

/** A subgroup L of G × H that grows as the reader touches pairs, its four traces, and the cosets that are matched. */
export default function Goursat() {
  const { which, l } = own.use();
  const [sort, setSort] = useState(false);
  const { g, h } = GIVEN[which];
  const p = pair[which];
  const n = size(g);
  const { a, a0, b, b0 } = traces(l, n);
  const [cols, rows] = sort ? [arrange(g, a, a0), arrange(h, b, b0)] : [all(g), all(h)];
  const k = a.length / a0.length;
  const set = (of: Group, s: number[]) => (s.length === size(of) ? "everything" : `{${list(of, s, 6)}}`);
  return (
    <>
      <Choose names={GIVEN.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, l: generated(pair[i], GIVEN[i].first) })} label="Which product" />
      <div className="duo">
        <div>
          <Grid
            cols={cols.map((x) => tight(g, x))}
            rows={rows.map((y) => tight(h, y))}
            label="All pairs. The first entry goes to the right, the second downwards."
            cell={(i, j) => {
              const v = cols[j] + n * rows[i];
              const inL = l.includes(v);
              return (
                <El key={v} g={p} x={v} look={inL ? "on" : undefined} pressed={inL} label={`${p.names[v]}`} on={() => own.set({ l: touch(p, l, v) })}>
                  {""}
                </El>
              );
            }}
          />
          <p className="lab ckey">The first entry goes to the right, the second downwards. Touch a pair outside of L to take it in, with all that is then generated. Touch one inside to begin again with it.</p>
          <p className="hands__acts">
            <button type="button" className="btn" aria-pressed={sort} onClick={() => setSort(!sort)}>
              {sort ? "Back to the usual order" : "Put the cosets beside each other"}
            </button>
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as CSSProperties}>
          <p className="big">{k === 1 ? "L is a product: the entries are independent." : a0.length === 1 && b0.length === 1 ? "Each entry determines the other one." : `Each entry tells the coset of the other: ${k} cosets are matched with ${k}.`}</p>
          <p>
            First entries: A is {set(g, a)}. Beside {h.names[0]} stand those of A<sub className="csub">0</sub> = {`{${list(g, a0, 6)}}`}.
          </p>
          <p>
            Second entries: B is {set(h, b)}. Beside {g.names[0]} stand those of B<sub className="csub">0</sub> = {`{${list(h, b0, 6)}}`}.
          </p>
          <p>
            So A is cut into {count(k, "coset")} and B into {count(b.length / b0.length, "coset")}, and L has {a.length} · {b0.length} = {count(l.length, "pair")}.
          </p>
        </div>
      </div>
    </>
  );
}
