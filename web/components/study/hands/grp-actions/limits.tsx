"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { listed } from "../grp-shared/board";
import { isPrime, orbitSizes, smallestPrime } from "./numbers";
import "./limits.css";

const GIVEN = [
  { name: "2 and 3", h: 2, n: 3 },
  { name: "5 and 3", h: 5, n: 3 },
  { name: "11 and 7", h: 11, n: 7 },
  { name: "35 and 4", h: 35, n: 4 },
  { name: "2 and 5", h: 2, n: 5 },
];

/** The order and the index of a subgroup, and the orbits that its other cosets may form. */
export default function Limits() {
  const [{ h, n }, put] = useState(GIVEN[0]);
  const sizes = orbitSizes(h, n);
  const long = sizes.at(-1)!;
  const order = h * n;
  const prime = n > 1 && smallestPrime(order) === n;
  return (
    <>
      <p className="big">
        H has <Scrub value={h} min={1} max={60} px={9} label="The order of H" on={(v) => put({ name: "", h: v, n })} /> {h === 1 ? "element" : "elements"} and <Scrub value={n} min={2} max={12} px={22} label="The number of cosets" on={(v) => put({ name: "", h, n: v })} /> cosets.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.h === h && x.n === n)} on={(i) => put(GIVEN[i])} label="Numbers to begin with" />
      <div className="limits" role="img" aria-label={`Sizes from 1 to ${n - 1}; allowed are ${listed(sizes)}`}>
        <span>H itself</span>
        {Array.from({ length: n - 1 }, (_, i) => i + 1).map((d) => (
          <b key={d} data-on={sizes.includes(d) || undefined} data-long={(sizes.includes(d) && d > 1) || undefined}>
            {d}
          </b>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          Besides H there {n === 2 ? "is one coset" : `are ${n - 1} cosets`}. So an orbit of H among them has at most {n - 1}, and its size divides {h}. {sizes.length === 1 ? "Only 1 is left." : `That leaves ${listed(sizes)}.`}
        </p>
        <p className="big">{sizes.length === 1 ? "No coset can move. H is normal." : `Cosets may move, up to ${long} in one orbit. The count does not decide.`}</p>
        <p>
          {sizes.length === 1
            ? prime
              ? `The index ${n} is the smallest prime that divides the order ${order}.`
              : isPrime(n)
                ? `The index ${n} is a prime, though not the smallest that divides ${order}. That does not matter here.`
                : `The index ${n} is no prime. It was not needed.`
            : `The prime ${smallestPrime(long)} is smaller than ${n} and divides ${h}. That is what gives H room.`}
        </p>
      </div>
    </>
  );
}
