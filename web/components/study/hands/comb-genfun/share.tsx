"use client";

import { Fragment, useState } from "react";
import { Choose, signed } from "../kit";
import { upTo } from "../grp-permutations/perm";
import { total } from "../comb-tally/count";
import { FACTORS, built, faces, shown } from "./series";
import { Poly } from "./poly";
import "./series.css";

const word = (p: number[]) => {
  if (p.some((c) => c < 0)) return "no die: a face cannot occur a negative number of times.";
  if (total(p) !== 6) return `no die with six faces: its coefficients add up to ${signed(total(p))}.`;
  if (p[0]) return `six faces, ${faces(p).join(", ")}, but one carries 0.`;
  return `the die ${faces(p).join(", ")}.`;
};

/** The eight factors are shared out between two dice. */
export default function Share() {
  const [k, set] = useState([1, 1, 1, 0]);
  const two = [built(k), built(k.map((x) => 2 - x))];
  const good = two.every((p) => p.every((c) => c >= 0) && total(p) === 6 && !p[0]);
  return (
    <>
      <p>Each of the four factors is there twice. How many of them does the first die get? The second gets the rest.</p>
      <div className="share">
        {FACTORS.map((f, i) => (
          <Fragment key={i}>
            <span><Poly p={f} /></span>
            <Choose names={["none", "one", "both"]} at={k[i]} on={(v) => set(k.map((x, j) => (j === i ? v : x)))} label={`How many factors ${shown(f)} go to the first die`} />
          </Fragment>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">{good ? (k[3] === 1 ? "Two ordinary dice." : "The two strange dice.") : "Not two dice as we want them."}</p>
        {upTo(2).map((i) => (
          <p key={i}>
            {i ? "The second" : "The first"}: <Poly p={two[i]} />. This is {word(two[i])}
          </p>
        ))}
      </div>
    </>
  );
}
