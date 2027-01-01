"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { cyc, generate, mul, one, same, show, type Perm } from "./perm";
import { Shelf } from "./shelf";

const S3 = [one(3), cyc(3, [1, 2]), cyc(3, [1, 3]), cyc(3, [2, 3]), cyc(3, [1, 2, 3]), cyc(3, [1, 3, 2])];
// The quaternion group acts on its own elements 1, i, j, k, −1, −i, −j, −k by multiplying from the left.
const I = [1, 4, 3, 6, 5, 0, 7, 2];
const J = [2, 7, 4, 1, 6, 3, 0, 5];
const NAMES = ["1", "i", "j", "k", "−1", "−i", "−j", "−k"];
const Q8 = generate(8, [I, J]).all.toSorted((a, b) => a[0] - b[0]);
const GROUPS: { all: Perm[]; name: (a: Perm) => string }[] = [
  { all: S3, name: (a) => (same(a, one(3)) ? "do nothing" : show(a)) },
  { all: Q8, name: (a) => NAMES[a[0]] },
];

/** All elements of a group, each once, in an order of the reader's own. */
export default function Order() {
  const [g, choose] = useState(0);
  const [used, take] = useState<number[]>([]);
  const [seen, note] = useState<Record<string, number>>({});
  const { all, name } = GROUPS[g];
  const now = used.reduce<Perm>((p, i) => mul(all[i], p), one(all[0].length));
  const add = (list: number[]) => {
    take(list);
    if (list.length < all.length) return;
    const end = name(list.reduce<Perm>((p, i) => mul(all[i], p), one(all[0].length)));
    note((s) => ({ ...s, [end]: (s[end] ?? 0) + 1 }));
  };
  const rest = () => {
    const left = one(all.length).filter((i) => !used.includes(i));
    for (let i = left.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [left[i], left[j]] = [left[j], left[i]];
    }
    return [...used, ...left];
  };
  const done = used.length === all.length;
  return (
    <>
      <Choose names={["Three books", "The quaternion group"]} at={g} on={(i) => (choose(i), take([]), note({}))} label="Which group" />
      <div className="gs-list" role="group" aria-label="The elements that are left">
        {all.map((a, i) => (
          <button key={i} type="button" disabled={used.includes(i)} onClick={() => add([...used, i])}>
            {name(a)}
          </button>
        ))}
      </div>
      {g === 0 && <><Shelf turned={now} /><p>The numbers are the names of the books. (1 2 3) puts 2 where 1 stands, 3 where 2 stands, and 1 where 3 stands.</p></>}
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as CSSProperties}>
        <p className="big">
          {done ? "At the end: " : used.length ? "So far: " : "Begin with any element. "}
          {used.length > 0 && name(now)}
        </p>
        {used.length > 0 && <p>Carried out one after the other: {used.map((i) => name(all[i])).join(", ")}. Each new one is multiplied from the left{g === 1 && ", so i and then j give ji = −k"}.</p>}
        {Object.keys(seen).length > 0 && (
          <p>
            Results so far:{" "}
            {Object.entries(seen)
              .map(([k, v]) => `${k} (${v} ${v === 1 ? "time" : "times"})`)
              .join(", ")}
            .
          </p>
        )}
      </div>
      <div className="choose">
        <button type="button" onClick={() => (done ? take([]) : add(rest()))}>
          {done ? "Once more" : "Take the rest at random"}
        </button>
        <button type="button" disabled={!used.length} onClick={() => take([])}>
          Put back
        </button>
      </div>
    </>
  );
}
