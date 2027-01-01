"use client";

import { useState } from "react";
import { Scrub, kept } from "../kit";
import { Boxes, Count, Pick, count, listed } from "../grp-shared/board";
import { type Group, alternating, closure, cyclic, dihedral, elements, named, order, symmetric } from "../grp-shared/groups";
import { fullPower, keeps, pieces, primesOf, sylows, translationOrbits } from "./sylow";

const [S3, A4, C12, D6] = [symmetric(3, "S₃"), alternating(4, "A₄"), cyclic(12, "C₁₂"), dihedral(6, "D₆")];
const a4 = (...xs: string[]) => xs.map((x) => named(A4, x)).sort((a, b) => a - b);
const GIVEN: { name: string; g: Group; s: number[] }[] = [
  { name: "four in A₄", g: A4, s: a4("e", "(1 2 3)", "(1 2)(3 4)", "(1 3)(2 4)") },
  { name: "a coset in A₄", g: A4, s: a4("(1 2 3)", "(1 3 4)", "(1 4 2)", "(2 4 3)") },
  { name: "six in A₄", g: A4, s: a4("e", "(1 2)(3 4)", "(1 2 3)", "(2 4 3)", "(1 3 2)", "(1 4 3)") },
  { name: "two in S₃", g: S3, s: [0, named(S3, "(1 2 3)")] },
];
const own = kept({ g: A4, s: GIVEN[0].s });

/** The reader's own subset, and what keeps it in its place. */
function Stays() {
  const { g, s } = own.use();
  const h = keeps(g, s);
  const cut = s.length ? pieces(g, s) : [];
  const n = order(g);
  const translates = n / h.length;
  const p = primesOf(s.length).length === 1 && fullPower(n, primesOf(s.length)[0]) === s.length ? primesOf(s.length)[0] : 0;
  return (
    <>
      <p>Put a set S together: press an element to take it in or to give it back.</p>
      <Pick what="S is" names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.g === g && x.s.join() === s.join())} on={(i) => own.set({ g: GIVEN[i].g, s: GIVEN[i].s })} label="A set to begin with" />
      <div className="duo duo--top">
        <div>
          <Boxes g={g} sets={[elements(g)]} label="The elements of the group" head={() => g.name} mark={(x) => (s.includes(x) ? "on" : undefined)} onEl={(x) => own.set({ s: s.includes(x) ? s.filter((y) => y !== x) : [...s, x].sort((a, b) => a - b) })} />
          <div style={{ marginTop: 9 }}>
            <Boxes g={g} sets={[h]} label="What keeps S in its place" head={() => "keeps S in its place"} mark={() => "found"} />
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {s.length ? (
            <>
              <p className="big">
                S has {count(s.length, "element")}, and {count(h.length, "element")} {h.length === 1 ? "keeps" : "keep"} it in its place.
              </p>
              <p>
                {cut.length === 1 ? (h.join() === s.join() ? "S is a subgroup, and it is its own stabiliser." : "S is a single coset of its stabiliser.") : `S falls into ${cut.length} cosets of its stabiliser, with ${count(h.length, "element")} each: ${cut.map((c) => `{${c.map((x) => g.names[x]).join(", ")}}`).join(", ")}.`}
              </p>
              <p>
                So S has {n}/{h.length} = {count(translates, "translate")}, itself included.{" "}
                {p ? (translates % p ? `${p} does not divide this number, and S has led to a subgroup of order ${s.length}.` : `${p} divides this number, and the stabiliser is too small.`) : ""}
              </p>
            </>
          ) : (
            <>
              <p className="big">S is empty.</p>
              <p>Everything keeps it in its place, and the bound says nothing about it. Take in an element, and at once the stabiliser has only one.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

const TWELVE = [C12, D6, A4];
const how = (g: Group, k: number) => new Set(elements(g).flatMap((x) => elements(g).map((y) => closure(g, [x, y])).filter((h) => h.length === k).map((h) => h.join()))).size;
/** All subsets of one size, in three groups with twelve elements, sorted into orbits. */
function All() {
  const [{ at, k }, put] = useState({ at: 2, k: 4 });
  const g = TWELVE[at];
  const orbits = translationOrbits(g, k);
  const all = orbits.reduce((n, [size, many]) => n + size * many, 0);
  const m = 12 / k;
  const least = 12 % k ? 0 : (orbits.find(([size]) => size === m)?.[1] ?? 0);
  const p = primesOf(k).length === 1 ? primesOf(k)[0] : 0;
  const full = p > 0 && fullPower(12, p) === k;
  const N = full ? sylows(g, p).length : how(g, k);
  return (
    <>
      <p className="big">
        All subsets with <Scrub value={k} min={1} max={11} px={24} label="The size of the subsets" on={(v) => put({ at, k: v })} /> {k === 1 ? "element" : "elements"}, in a group with 12.
      </p>
      <Pick what="The group" names={TWELVE.map((x) => x.name)} at={at} on={(i) => put({ at: i, k })} label="Which group" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          There are {all}, in any group with 12 elements. In {g.name} they form {listed(orbits.map(([size, many]) => `${many} ${many === 1 ? "orbit" : "orbits"} of ${size}`))}.
        </p>
        {k === 1 ? (
          <p>They are the cosets of {`{${g.names[0]}}`}. One orbit, and one subgroup with one element.</p>
        ) : 12 % k ? (
          <p>{k} does not divide 12, and there is no subgroup with {k} elements. No orbit has fewer members than {Math.min(...orbits.map(([size]) => size))}.</p>
        ) : least ? (
          <p>
            {Count(least, "orbit has", "orbits have")} only 12/{k} = {m} members, the least possible. Each is a subgroup with {k} elements and its other left cosets. So {g.name} has {count(N, "such subgroup")}.
          </p>
        ) : (
          <p>No orbit has as few as 12/{k} = {m} members. So {g.name} has no subgroup with {k} elements. {k} is not a power of a prime, and the theorem does not promise one.</p>
        )}
        {full && (
          <p>
            The other {all - m * N} lie in orbits whose sizes {p} divides. {N === 1 ? "" : `${N} − 1 = ${N - 1} is a multiple of ${p}. `}Take another group: the total stays, and the number of subgroups may change, but not modulo {p}.
          </p>
        )}
        {k === 2 && <p>2 is not the full power of 2 in 12. Now 2 divides the total, {all}, but only once. So some orbit has a size that 4 does not divide, and its stabilisers have order 2.</p>}
      </div>
    </>
  );
}

export default function OwnSubset({ show = "stays" }: { show?: "stays" | "all" }) {
  return show === "stays" ? <Stays /> : <All />;
}
