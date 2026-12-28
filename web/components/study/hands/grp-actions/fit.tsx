"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { count, listed } from "../grp-shared/board";
import { coreIndices, factorial } from "./numbers";

const GIVEN = [
  { name: "36, four cosets", h: 9, n: 4 },
  { name: "24, four cosets", h: 6, n: 4 },
  { name: "60, five cosets", h: 12, n: 5 },
  { name: "75, three cosets", h: 25, n: 3 },
];

/** Two numbers, the order of a subgroup and its index, and all that they allow for the core. */
export default function Fit() {
  const [{ h, n }, put] = useState(GIVEN[0]);
  const order = h * n;
  const f = factorial(n);
  const all = coreIndices(order, n);
  const fits = f % order === 0;
  const forced = all.length === 1;
  return (
    <>
      <p className="big">
        A subgroup H with <Scrub value={h} min={1} max={60} px={9} label="The order of H" on={(v) => put({ name: "", h: v, n })} /> {h === 1 ? "element" : "elements"} and <Scrub value={n} min={1} max={7} px={30} label="The number of cosets" on={(v) => put({ name: "", h, n: v })} /> {n === 1 ? "coset" : "cosets"}, in a group with {order}.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.h === h && x.n === n)} on={(i) => put(GIVEN[i])} label="Numbers to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as React.CSSProperties}>
        <p>
          The group moves {count(n, "coset")}, and {count(n, "thing")} can be moved in {n}! = {f} {f === 1 ? "way" : "ways"}. {fits ? `Its order ${order} divides ${f}. So by the count it may fit into S${"₀₁₂₃₄₅₆₇"[n]}.` : `Its order ${order} does not divide ${f}. So it does not fit into S${"₀₁₂₃₄₅₆₇"[n]}.`}
        </p>
        <p>
          The index of the core is a multiple of {n}, and divides {f} and {order}: it is {all.length === 1 ? all[0] : `${listed(all).replace(" and ", " or ")}`}. So the core has {listed(all.map((i) => order / i)).replace(" and ", " or ")} {all.length === 1 && order / all[0] === 1 ? "element" : "elements"}.
        </p>
        <p className="big">
          {n === 1
            ? "H is the whole group, and there is nothing to find."
            : order === n
              ? "H is {e}, and so is its core. The count finds nothing here."
              : forced
                ? "H itself is normal. The numbers leave no other possibility."
                : fits
                  ? "The count forces nothing. As far as it goes, the core may be {e}."
                  : "There must be a normal subgroup inside H, larger than {e}."}
        </p>
      </div>
    </>
  );
}
