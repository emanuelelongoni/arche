"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { affine, fano, generate, meet, normaliser, one, stabiliser, type Group } from "./perm";
import "./solvable.css";

type Case = { all: Group; parts: [number, number, Group[]][] };
const CASES: { name: string; make: () => Case }[] = [
  {
    name: "The 42 maps modulo 7",
    make: () => {
      const all = affine(7, [3]);
      return { all, parts: [[2, 2, [affine(7, [2])]], [3, 3, [affine(7, [6])]], [7, 7, one(7).map((x) => stabiliser(all, x))]] };
    },
  },
  {
    name: "The polygon with 15 corners",
    make: () => {
      const turn = (k: number) => one(15).map((x) => (x + k) % 15);
      const flip = (k: number) => one(15).map((x) => (2 * k - x + 15) % 15);
      return { all: affine(15, [14]), parts: [[2, 2, [generate(15, [turn(1)])]], [3, 3, one(3).map((k) => generate(15, [turn(3), flip(k)]))], [5, 5, one(5).map((k) => generate(15, [turn(5), flip(k)]))]] };
    },
  },
  {
    name: "The simple group with 168",
    make: () => {
      const all = fano();
      const sevens = new Map(all.all.filter((a) => a.every((v, i) => v !== i)).map((a) => generate(7, [a])).map((h) => [[...h.has].sort().join(), h]));
      return { all, parts: [[2, 8, [...sevens.values()].map((h) => normaliser(all, h))], [3, 3, []], [7, 7, one(7).map((x) => stabiliser(all, x))]] };
    },
  },
];

/** One subgroup for each prime, with the full power of this prime as index, and their intersections. */
export default function Meet() {
  const [c, choose] = useState(0);
  const [at, move] = useState([0, 0, 0]);
  const [on, set] = useState([true, false, true]);
  const { all, parts } = useMemo(() => CASES[c].make(), [c]);
  const taken = parts.filter((p, i) => on[i] && p[2].length);
  const cut = parts.reduce<Group>((g, p, i) => (on[i] && p[2].length ? meet(g, p[2][at[i] % p[2].length]) : g), all);
  const n = all.all.length;
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), move([0, 0, 0]))} label="Which group" />
      {parts.map(([p, index, list], i) => (
        <div key={i} className="gs-row">
          <span>Index {index}</span>
          <div className="gs-list">
            {list.length ? (
              <>
                <button type="button" aria-pressed={on[i]} onClick={() => set(on.map((v, j) => (j === i ? !v : v)))}>
                  {n / index} elements
                </button>
                {list.length > 1 && (
                  <button type="button" onClick={() => move(at.map((v, j) => (j === i ? v + 1 : v)))}>
                    take another one
                  </button>
                )}
              </>
            ) : (
              <span data-miss>There is none for the prime {p}.</span>
            )}
          </div>
        </div>
      ))}
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as CSSProperties}>
        <p className="big">
          {taken.length > 1 ? "The intersection has" : taken.length ? "This subgroup has" : "The whole group has"} {cut.all.length} {cut.all.length === 1 ? "element" : "elements"}.
        </p>
        {taken.length > 1 && (
          <p>
            Its index is {n / cut.all.length} = {taken.map((p) => p[1]).join(" · ")}, whichever you take.
          </p>
        )}
      </div>
    </>
  );
}
