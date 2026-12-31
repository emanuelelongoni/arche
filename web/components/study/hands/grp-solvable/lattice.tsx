"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { affine, cyc, divisors, generate, lacking, one, subgroups, upToConjugation, type Group } from "./perm";
import "./solvable.css";

const PAIRS = one(9).slice(1).map((i) => [i % 3, Math.floor(i / 3)]);
const matrix = (a: number, b: number, c: number, d: number) => PAIRS.map(([x, y]) => ((a * x + b * y) % 3) + 3 * ((c * x + d * y) % 3) - 1);
const CASES: { name: string; make: () => Group }[] = [
  { name: "S₄", make: () => generate(4, [cyc(4, [1, 2]), cyc(4, [1, 2, 3, 4])]) },
  { name: "A₄ × C₂", make: () => generate(6, [cyc(6, [1, 2, 3]), cyc(6, [1, 2], [3, 4]), cyc(6, [5, 6])]) },
  { name: "24 matrices modulo 3", make: () => generate(8, [matrix(1, 1, 0, 1), matrix(1, 0, 1, 1)]) },
  { name: "The hexagon", make: () => affine(6, [5]) },
];

/** All subgroups up to conjugation, and for each the divisors for which it has a subgroup. */
export default function Lattice() {
  const [c, choose] = useState(0);
  const { list, all } = useMemo(() => {
    const g = CASES[c].make();
    const all = subgroups(g);
    return { all, list: upToConjugation(g, all).reverse() };
  }, [c]);
  const [at, pick] = useState(0);
  const h = list[Math.min(at, list.length - 1)].h;
  const none = lacking(h, all);
  const fails = list.filter((v) => lacking(v.h, all).length);
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), pick(0))} label="Which group" />
      <p>Its subgroups, up to conjugation, by their numbers of elements. Test each.</p>
      <div className="gs-list" role="group" aria-label="Subgroups">
        {list.map((v, i) => (
          <button key={i} type="button" aria-pressed={v.h === h} aria-label={`${v.h.all.length} elements, ${v.count} conjugate`} onClick={() => pick(i)}>
            {v.h.all.length}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as CSSProperties}>
        <div className="gs-row">
          <span>Divisors of its number of elements</span>
          <div className="gs-list">
            {divisors(h.all.length).map((d) => (
              <span key={d} data-in={!none.includes(d) || undefined} data-miss={none.includes(d) || undefined}>
                {d}
              </span>
            ))}
          </div>
        </div>
        <p className="big">{none.length ? `This subgroup has none with ${none.join(" and ")} elements.` : "This subgroup has one for every divisor."}</p>
        <p>{fails.length ? "Some subgroup of this group fails, so the group fails the test." : "Every subgroup passes, so the group passes the test."}</p>
      </div>
    </>
  );
}
