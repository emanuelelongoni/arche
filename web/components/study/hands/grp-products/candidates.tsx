"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { C, candidates, direct } from "./builds";
import { A4, D4, D6, Q8, S3, S4, clock, conj, dihedral, isNormal, meet, size, subgroups, type Group } from "../grp-cosets/groups";
import { centraliser } from "../grp-cosets/carried";
import { El } from "../grp-cosets/parts";
import { and, count, list } from "../grp-cosets/said";
import "./candidates.css";
import { Raised } from "../grp-cosets/raised";

const D5 = dihedral(5, "symmetries of a pentagon");
const GROUPS: { g: Group; name: string }[] = [
  { g: D4, name: "symmetries of a square" },
  { g: Q8, name: "±1, ±i, ±j, ±k" },
  { g: clock(12), name: "clock with 12 hours" },
  { g: clock(8), name: "clock with 8 hours" },
  { g: S3, name: "permutations of 1, 2, 3" },
  { g: A4, name: "even permutations of 1, 2, 3, 4" },
  { g: D5, name: "symmetries of a pentagon" },
  { g: D6, name: "symmetries of a hexagon" },
  { g: S4, name: "permutations of 1, 2, 3, 4" },
  { g: direct(C(2), C(2)), name: "pairs of 0 and 1" },
  { g: direct(S3, C(2)), name: "S₃ × C₂" },
];
const OFFER = { meet: [0, 1, 2, 3, 4, 5], classes: [0, 6, 7, 5, 8, 9, 10] };
const START = { meet: 1, classes: 3 };
const inner = (g: Group) => subgroups(g).filter((n) => isNormal(g, n) && n.length > 1 && n.length < size(g));
const own = kept<{ g: number | null; n: Record<number, number> }>({ g: null, n: {} });

/** The search for a complement of a normal subgroup N: all subgroups of the right order, and what they have in common with N (`meet`), or the complements, sorted into those that conjugation carries to each other (`classes`). */
export default function Candidates({ show = "meet" }: { show?: "meet" | "classes" }) {
  const state = own.use();
  const offer = OFFER[show];
  const which = state.g !== null && offer.includes(state.g) ? state.g : offer[0];
  const { g } = GROUPS[which];
  const normal = inner(g);
  const at = Math.min(state.n[which] ?? (which === 0 ? START[show] : 0), normal.length - 1);
  const n = normal[at];
  const { of, good, classes } = candidates(g, n);
  const index = size(g) / n.length;
  const shared = of.length ? of.reduce((a, b) => meet(a, b)).filter((x) => x && n.includes(x)) : [];
  const spread = [...new Set(classes.map((c) => c.length))];
  const still = (h: number[]) => meet(n, centraliser(g, h)).length;
  const loose = classes.length === 1 && good.length > 1 && n.map((a) => [a, conj(g, a, good[0][1])]).find(([, x]) => !good[0].includes(x));
  return (
    <Raised>
      <Choose names={offer.map((i) => GROUPS[i].name)} at={offer.indexOf(which)} on={(i) => own.set({ g: offer[i] })} label="Which group" />
      <p className="lab">The normal subgroups, without the trivial one and the whole group. Touch one to take it for N.</p>
      <div className="cand" role="group" aria-label="The normal subgroup N">
        {normal.map((m, i) => (
          <button key={i} type="button" className="cand__n" aria-pressed={i === at} onClick={() => own.set({ g: which, n: { ...state.n, [which]: i } })}>
            {list(g, m, m.length > 6 ? 4 : 6)}
          </button>
        ))}
      </div>
      <p className="lab">{show === "meet" ? `All subgroups with ${index} elements, as many as N has cosets. Yellow: the elements that lie in N.` : `All complements of N. Those that conjugation carries to each other stand in one frame.`}</p>
      <div className="cand cand--of">
        {(show === "meet" ? of.map((h) => [h]) : classes).map((c, i) => (
          <div key={i} className="cpiece" data-off={(show === "meet" && meet(c[0], n).length > 1) || undefined}>
            {c.map((h, j) => (
              <span key={j} className="cand__h">
                {h.map((x) => (
                  <El key={x} g={g} x={x} look={x === 0 ? "soft" : n.includes(x) ? "warm" : "on"} />
                ))}
              </span>
            ))}
          </div>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
        <p className="big">{good.length === 0 ? "N has no complement." : `N has ${good.length === 1 ? "one complement" : count(good.length, "complement")}${show === "classes" && good.length > 1 ? `, in ${count(classes.length, "class", "classes")}` : ""}.`}</p>
        {show === "meet" ? (
          <p>
            {good.length
              ? `${good.length === of.length ? (of.length === 1 ? "The only subgroup of the right order meets N" : "Every subgroup of the right order meets N") : `Of the ${of.length} subgroups of the right order ${good.length === 1 ? "one meets N" : `${good.length} meet N`}`} only in ${g.names[0]}.`
              : of.length === 0
                ? `There is not even a subgroup with ${index} elements.`
                : shared.length
                  ? `${of.length === 1 ? "The only subgroup" : of.length === 2 ? "Both subgroups" : `All ${of.length} subgroups`} of the right order ${of.length === 1 ? "contains" : "contain"} ${and(shared.slice(0, 3).map((x) => g.names[x]))}, which ${shared.length === 1 ? "lies" : "lie"} in N.`
                  : `Each of the ${of.length} subgroups of the right order has an element of N other than ${g.names[0]}.`}
          </p>
        ) : (
          good.length > 0 && (
            <>
              <p>
                {classes.length === 1
                  ? good.length === 1
                    ? "It is the only one, so conjugation carries it to itself."
                    : `Conjugation carries each of them to every other.${loose ? ` For instance, ${g.names[loose[0]]} carries ${g.names[good[0][1]]} to ${g.names[loose[1]]}.` : ""}`
                  : `They have ${spread.length === 1 ? `${spread[0] === 1 ? "one member" : `${spread[0]} members`} each` : `${and(classes.map((c) => c.length))} members`}. All are isomorphic, but not all are conjugate.`}
              </p>
              <p>
                {classes.map((c) => `${n.length} : ${still(c[0])} = ${c.length}`).filter((t, i, l) => l.indexOf(t) === i).join(", and ")}: the number of elements of N, divided by the number of those that commute with the complement.
              </p>
            </>
          )
        )}
      </div>
    </Raised>
  );
}
