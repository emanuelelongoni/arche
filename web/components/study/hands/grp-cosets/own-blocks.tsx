"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { Q8, S3, all, at, clock, conj, inverse, isSubgroup, size, touch, type Group } from "./groups";
import { areCosets, blockOf, blocks, byCosets, clash, mixed, recolour, thrown } from "./blocks";
import { PickSet } from "./parts";
import { beside, count, list, tight } from "./said";
import "./own-blocks.css";
import { Raised } from "./raised";

/** The reader's own cut of a group: c[x] is the number of the block of x. */
const C6 = clock(6);
const GROUPS: { g: Group; name: string; h: number[] }[] = [
  { g: S3, name: "permutations of 1, 2, 3", h: [0, at(S3, "(1 2)")] },
  { g: C6, name: "clock with 6 hours", h: [0, 3] },
  { g: Q8, name: "±1, ±i, ±j, ±k", h: [0, 4] },
];
const MOST = 6;
const own = kept<{ which: number; c: number[] }>({ which: 0, c: byCosets(S3, GROUPS[0].h) });
const rest = (g: Group) => all(g).map((x) => (x ? 1 : 0));

/** Subgroups, and what they do with their cosets. */
function BySubgroup({ g, h, c }: { g: Group; h: number[]; c: number[] }) {
  const n = (x: number) => g.names[x];
  const bad = thrown(g, h);
  const squares = blocks(g, c).length ** 2;
  return (
    <Raised>
      <p className="big">{bad ? `${count(mixed(g, c), "square")} of ${squares} ${mixed(g, c) === 1 ? "has" : "have"} more than one colour.` : `${squares === 1 ? "The one square has one colour." : `All ${squares} squares have one colour.`} The blocks multiply.`}</p>
      {bad ? (
        <p>
          Carry h = {n(bad[0])} past b = {n(bad[1])}. On the other side it is b⁻¹hb = {n(conj(g, inverse(g, bad[1]), bad[0]))}, and this is not in H. So {n(0)} and h are in one block, but {n(0)} · b = {n(bad[1])} and h · b = {n(g.t[bad[0]][bad[1]])} are not.
        </p>
      ) : (
        <p>
          {g.sum ? "In this group nothing changes when it is carried past another element. So it is like this for each subgroup." : h.length === 1 ? "Each block is a single element, and one multiplies as in the group itself." : h.length === size(g) ? "There is only one block." : `Whatever b is, b⁻¹hb lies in H again for each h in H = {${list(g, h)}}.`}
        </p>
      )}
    </Raised>
  );
}

function Any({ g, c }: { g: Group; c: number[] }) {
  const n = (x: number) => g.names[x];
  const [bad, e, k] = [clash(g, c), blockOf(g, c, 0), blocks(g, c).length];
  if (!bad)
    return (
      <>
        <p className="big">Your {k === 1 ? "one block" : `${k} blocks`} multiply.</p>
        <p>
          The block of {n(0)} is {"{"}
          {list(g, e)}
          {"}"}. It is a normal subgroup, and {k === 1 ? "it is everything." : "the other blocks are its cosets."}
        </p>
        <p>{k > 1 && k < size(g) ? "Move one element into another block, and see what breaks." : ""}</p>
      </>
    );
  const [a, a2, b, b2] = bad;
  const [p, q] = a === a2 ? [b, b2] : [a, a2];
  return (
    <Raised>
      <p className="big">Your blocks do not multiply.</p>
      <p>
        {n(p)} and {n(q)} lie in one block. But {beside(g, a, b)} = {n(g.t[a][b])} and {beside(g, a2, b2)} = {n(g.t[a2][b2])} do not.
      </p>
      <p>
        The block of {n(0)} is {"{"}
        {list(g, e)}
        {"}"}. {!isSubgroup(g, e) ? "It is not a subgroup." : !areCosets(g, c) ? "It is a subgroup, but the other blocks are not its cosets." : "It is a subgroup, and the blocks are its left cosets. But it is not normal."}
      </p>
    </Raised>
  );
}

/** A multiplication table coloured by blocks: by the left cosets of a subgroup (`cosets`), or by any blocks that the reader makes (`any`). */
export default function OwnBlocks({ show = "cosets" }: { show?: "cosets" | "any" }) {
  const { which, c } = own.use();
  const g = GROUPS[which].g;
  // The part about subgroups speaks of the block of e, filled up if the reader has made other blocks below.
  const h = areCosets(g, c) ? blockOf(g, c, 0) : null;
  const order = blocks(g, c).flat();
  const last = (i: number) => c[order[i]] !== c[order[i + 1]];
  const table = (
    <div className="btable" role="img" aria-label="The table of all products, coloured by blocks" style={{ "--n": size(g) } as CSSProperties}>
      <i />
      {order.map((x, j) => (
        <i key={x} data-v={(j < order.length - 1 && last(j)) || undefined}>
          {tight(g, x)}
        </i>
      ))}
      {order.map((x, i) => [
        <i key={`r${x}`}>{tight(g, x)}</i>,
        ...order.map((y, j) => (
          <b key={`${x},${y}`} data-b={c[g.t[x][y]]} data-v={(j < order.length - 1 && last(j)) || undefined} data-u={(i < order.length - 1 && last(i)) || undefined}>
            {tight(g, g.t[x][y])}
          </b>
        )),
      ])}
    </div>
  );
  return (
    <Raised>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, c: byCosets(GROUPS[i].g, GROUPS[i].h) })} label="Which group" />
      {show === "cosets" ? (
        <>
          <PickSet g={g} name="H" set={h ?? []} look="on" on={(x) => own.set({ c: byCosets(g, touch(g, h ?? [0], x)) })} />
          <p className="cels__fill lab">{h ? "An element that you touch comes in with all that it generates. One that is in begins a new subgroup." : "The blocks that you made below are not the cosets of a subgroup. Touch an element to begin with a subgroup again."}</p>
        </>
      ) : (
        <>
          <div className="cels cels--row" role="group" aria-label="The elements and their blocks">
            <div>
              {all(g).map((x) => (
                <button key={x} type="button" className="cel" data-b={c[x]} aria-label={`${g.names[x]}, in the block of ${list(g, blockOf(g, c, x), 12)}`} onClick={() => own.set({ c: recolour(g, c, x, MOST) })}>
                  {tight(g, x)}
                </button>
              ))}
            </div>
          </div>
          <div className="hands__acts">
            <span className="lab">Touch an element to move it into the next block. Or begin with</span>
            <button type="button" className="btn" onClick={() => own.set({ c: rest(g) })}>
              {g.names[0]} and the rest
            </button>
            <button type="button" className="btn" onClick={() => own.set({ c: byCosets(g, GROUPS[which].h) })}>
              {"{"}
              {list(g, GROUPS[which].h)}
              {"}"} and its cosets
            </button>
          </div>
        </>
      )}
      <div className="duo">
        {table}
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          {show === "any" ? <Any g={g} c={c} /> : h ? <BySubgroup g={g} h={h} c={c} /> : <p>There is no subgroup to speak of.</p>}
        </div>
      </div>
    </Raised>
  );
}
