"use client";

import { useState, type ReactNode } from "react";
import { Choose } from "../kit";
import { Chip, count } from "../grp-shared/board";
import { gcd, nextOnes, unitSums } from "./numbers";

/** The class equations with few classes that belong to a group. */
const GROUPS: Record<string, string> = {
  "2,2": "the group with two elements",
  "3,3,3": "the cyclic group with three elements",
  "2,3,6": "S₃",
  "4,4,4,4": "the two groups with four elements",
  "2,5,5,10": "the symmetries of a pentagon",
  "3,3,4,12": "A₄",
};
/** Why the numbers of a sum cannot be the orders of the centralisers in a group, as far as a glance shows it. */
export function verdict(ms: number[]): ReactNode {
  const n = ms.at(-1)!;
  const named = GROUPS[ms.join()];
  if (named) return `They are those of ${named}.`;
  const bad = ms.find((m) => n % m);
  if (bad) return `But no group has them: ${bad} would be the order of a subgroup, and it does not divide ${n}.`;
  const central = ms.filter((m) => m === n).length;
  if (n % central) return `But no group has them: ${central} elements would commute with everything, and ${central} does not divide ${n}.`;
  if (ms.length === 4 && n > 12) return `But no group has them: the largest finite group with four classes has twelve elements, and not ${n}.`;
  const small = ms.find((m) => m < n && m <= central);
  if (small) return `But no group has them: ${central} elements would commute with everything, so whatever an element commutes with would be more than ${small}.`;
  if (central > 1 && n / central < 4) return `But no group has them: the ${central} elements that commute with everything would have index ${n / central}, and a group that is not abelian has at least 4 there.`;
  return `The sizes of the classes would be ${ms.map((m) => n / m).reverse().join(", ")}. Whether a group has them, the equation does not say.`;
}

/** One as a sum of fractions, found from the largest on. */
export default function Ones() {
  const [k, choose] = useState(3);
  const [ms, put] = useState<number[]>([2]);
  const [top, below] = ms.reduce(([t, b], m) => [t * m - b, b * m], [1, 1]);
  const d = gcd(top, below);
  const left = k - ms.length;
  const next = left ? nextOnes(left, top / d, below / d, ms.at(-1) ?? 1) : [];
  const all = unitSums(k);
  const rest = `${top / d}/${below / d}`;
  return (
    <>
      <p>Write 1 as a sum of fractions, the largest first. Offered is each fraction that is at least its share of what is missing, and not too large.</p>
      <Choose names={["two", "three", "four"].map((x) => `${x} classes`)} at={k - 2} on={(i) => { choose(i + 2); put([]); }} label="How many fractions" />
      <p className="big">
        1 = {ms.map((m) => `1/${m}`).join(" + ")}
        {left > 0 && `${ms.length ? " + " : ""}${Array(left).fill("?").join(" + ")}`}
      </p>
      <div className="boxes" style={{ minHeight: 84, alignContent: "flex-start" }}>
        {next.map((m) => (
          <Chip key={m} name={`1/${m}`} on={() => put([...ms, m])} />
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        {left ? (
          next.length ? (
            <p>
              {ms.length ? `${rest} is still missing, in ${count(left, "fraction")}.` : `The largest of ${k} fractions is at least 1/${k}, and it is less than 1.`} {next.length === 1 ? "There is one choice." : `There are ${next.length} choices.`}
            </p>
          ) : (
            <p>
              {rest} is still missing, and it is no fraction with numerator 1. This way is closed. Take the last step back.
            </p>
          )
        ) : (
          <>
            <p>
              A sum. If these are the orders of the centralisers, the group has {ms.at(-1)} {ms.at(-1) === 1 ? "element" : "elements"}, the largest of them.
            </p>
            <p>{verdict(ms)}</p>
          </>
        )}
        <p>There {all.length === 1 ? "is" : "are"} {count(all.length, "sum")} of this kind in all{all.length > 1 ? `, and the largest denominator in them is ${Math.max(...all.flat())}` : ""}.</p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={!ms.length} onClick={() => put(ms.slice(0, -1))}>
          One step back
        </button>
      </p>
    </>
  );
}
