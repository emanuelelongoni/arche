"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { S3, V4, generated, inverse, leaves, residues, size, upTo, type Group } from "./groups";
import { Chips } from "./parts";
import { beside } from "./said";

const CLOCK = residues(12);
/** What the group writes for a product and for an inverse. */
const WAYS: { g: Group; name: string; start: number[]; sum?: boolean }[] = [
  { g: S3, name: "the permutations of 1, 2, 3", start: [0, 3, 4] },
  { g: CLOCK, name: "the clock with 12 hours", start: [0, 4, 6], sum: true },
  { g: V4, name: "four elements e, a, b, c", start: [1, 2] },
];

/** A subset of a small group, chosen by the reader: which tests it passes, and what has to come along. */
export default function OwnSet() {
  const [{ which, set, came }, put] = useState({ which: 0, set: WAYS[0].start, came: -1 });
  const { g, sum } = WAYS[which];
  const n = (i: number) => g.names[i];
  const times = (a: number, b: number) => (sum ? `${n(a)} + ${n(b)}` : beside(n(a), n(b)));
  const inv = (a: number) => (sum ? `the negative of ${n(a)}` : `the inverse of ${n(a)}`);
  const products = leaves(g, set, "ab");
  const single = leaves(g, set, "ab⁻¹");
  const lone = set.find((a) => !set.includes(inverse(g, a)));
  const good = set.length > 0 && !single;
  const missing = products?.out ?? (set.length ? (lone === undefined ? undefined : inverse(g, lone)) : 0);
  const all = generated(g, set);
  const change = (next: number[], came = -1) => put({ which, set: next.sort((a, b) => a - b), came });
  return (
    <>
      <Choose names={WAYS.map((w) => w.name)} at={which} on={(i) => put({ which: i, set: WAYS[i].start, came: -1 })} label="Which group" />
      <p>Touch the elements that shall belong to your set H.</p>
      <Chips names={g.names} look={(i) => (i === came ? "soft" : set.includes(i) ? "on" : undefined)} on={(i) => change(set.includes(i) ? set.filter((x) => x !== i) : [...set, i])} label="The elements of the group" />
      <div className="duo duo--even">
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{good ? `H is a subgroup with ${set.length === 1 ? "one element" : `${set.length} elements`}.` : "H is not a subgroup."}</p>
          <ul className="holds">
            <li data-no={!!products || undefined}>{products ? `${times(products.a, products.b)} = ${n(products.out)} is not in H.` : set.length ? `Every ${sum ? "sum" : "product"} of two elements of H is in H.` : `There is nothing to ${sum ? "add" : "multiply"}.`}</li>
            <li data-no={!set.includes(0) || undefined}>{set.includes(0) ? `${n(0)} is in H.` : `${n(0)} is not in H.`}</li>
            <li data-no={lone !== undefined || undefined}>{lone === undefined ? (set.length ? "Every inverse is in H." : "There is nothing to invert.") : `${inv(lone)[0].toUpperCase()}${inv(lone).slice(1)} is ${n(inverse(g, lone))}, and it is not in H.`}</li>
          </ul>
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
            <p className="lab">the single condition: {sum ? "a − b" : "ab⁻¹"} in H for all a, b in H</p>
            <p>
              {single
                ? `The first element ${n(single.a)}, and as the second ${n(single.b)}: ${sum ? `${n(single.a)} − ${n(single.b)}` : `the first times the inverse of the second`} is ${n(single.out)}, and this is missing.`
                : set.length
                  ? `${sum ? "a − b" : "ab⁻¹"} is always in H. So H passes, and it passes the three tests on the left too.`
                  : `No a and b can break it. But H is empty, and this is why the condition alone is not enough.`}
            </p>
            <p>{!good && (all.length === size(g) ? "Whoever puts in what is missing, again and again, ends with the whole group." : `Whoever puts in what is missing, again and again, ends with ${all.length} ${all.length === 1 ? "element" : "elements"}.`)}</p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={good} onClick={() => change([...set, missing!], missing)}>
              Put in what is missing
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
