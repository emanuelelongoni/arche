"use client";

import { useState } from "react";
import { upTo } from "../grp-foundations/groups";
import { Chips } from "../grp-foundations/parts";
import "./own-lamps.css";

const ELEMENTS = upTo(8).map((i) => i + 1);
const either = (a: number[], b: number[]) => ELEMENTS.filter((x) => a.includes(x) !== b.includes(x));
const say = (s: number[]) => (s.length ? `{${s.join(", ")}}` : "∅");

/** Three finite sets of the reader's own, and what lies in exactly one of two. */
export default function ThreeSets() {
  const [sets, put] = useState([
    [1, 2, 3],
    [2, 3, 4],
    [3, 5],
  ]);
  const [A, B, C] = sets;
  const [ab, bc] = [either(A, B), either(B, C)];
  const all = either(ab, C);
  const thrice = all.filter((x) => A.includes(x) && B.includes(x) && C.includes(x));
  const change = (i: number, x: number) => put(sets.map((s, j) => (i !== j ? s : s.includes(x) ? s.filter((y) => y !== x) : [...s, x].sort((a, b) => a - b))));
  return (
    <>
      <p>Touch the numbers that shall belong to A, to B and to C.</p>
      <div className="lamps">
        {["A", "B", "C"].map((name, i) => [
          <span key={name} className="lamps__sum">
            {name}
          </span>,
          <Chips key={`c${name}`} names={ELEMENTS.map(String)} look={(k) => (sets[i].includes(ELEMENTS[k]) ? "on" : undefined)} on={(k) => change(i, ELEMENTS[k])} label={`The set ${name}`} />,
        ])}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          A △ B = {say(ab)}, and then (A △ B) △ C = {say(all)}.
          <br />
          B △ C = {say(bc)}, and then A △ (B △ C) = {say(either(A, bc))}.
        </p>
        <p className="big">{all.length ? "Both ways give the same set." : "Both ways give the empty set, the identity."}</p>
        <p>
          {thrice.length ? `${thrice.join(", ")} ${thrice.length === 1 ? "lies" : "lie"} in all three sets and ${thrice.length === 1 ? "is" : "are"} in the result. What lies in just two of them is not.` : "Put one number into all three sets, and see whether it is in the result."}{" "}
          {!all.length && "So C = A △ B: each of the three is made from the two others."}
        </p>
      </div>
    </>
  );
}
