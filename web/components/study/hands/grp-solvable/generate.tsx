"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { contains, cyc, divisors, generate, one, same, show } from "./perm";
import "./solvable.css";

const S4 = generate(4, [cyc(4, [1, 2]), cyc(4, [1, 2, 3, 4])]);
const A4 = generate(4, [cyc(4, [1, 2, 3]), cyc(4, [2, 3, 4])]);
const sorted = (g: typeof S4) => g.all.filter((a) => !same(a, one(4))).toSorted((a, b) => show(a).length - show(b).length || show(a).localeCompare(show(b)));

/** Choose some permutations, and see the subgroup that they generate. */
export default function Generate() {
  const [c, choose] = useState(0);
  const [on, set] = useState<string[]>(["(1 2)"]);
  const [found, find] = useState<number[]>([1, 2]);
  const list = sorted(c ? A4 : S4);
  const h = generate(4, list.filter((a) => on.includes(show(a))));
  const press = (s: string) => {
    const next = on.includes(s) ? on.filter((v) => v !== s) : [...on, s];
    set(next);
    find([...found, generate(4, list.filter((a) => next.includes(show(a)))).all.length]);
  };
  const all = divisors(c ? 12 : 24);
  return (
    <>
      <Choose names={["In S₄", "In A₄"]} at={c} on={(i) => (choose(i), set([]), find([1]))} label="In which group" />
      <p>Choose permutations. The coloured ones lie in the subgroup that they generate. So does e, which has no button and is counted too.</p>
      <div className="gs-list" role="group" aria-label="Permutations">
        {list.map((a) => (
          <button key={show(a)} type="button" aria-pressed={on.includes(show(a))} data-in={contains(h, a) || undefined} onClick={() => press(show(a))}>
            {show(a)}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
        <p className="big">
          They generate a subgroup with {h.all.length} {h.all.length === 1 ? "element" : "elements"}.
        </p>
        <div className="gs-row">
          <span>Found so far</span>
          <div className="gs-list">
            {all.map((d) => (
              <span key={d} data-in={found.includes(d) || undefined} data-miss={!found.includes(d) || undefined}>
                {d}
              </span>
            ))}
          </div>
        </div>
      </div>
      <div className="choose">
        <button type="button" onClick={() => set([])}>
          Choose none
        </button>
      </div>
    </>
  );
}
