"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Table, whole } from "../lin-shared/parts";
import { different, pair, solutions, sums } from "./sums";
import "./invariant.css";

const GIVEN = [
  { name: "the opening", v: [0, 1, 1] },
  { name: "t³ = 2", v: [0, 0, 2] },
  { name: "two are equal", v: [0, 3, -2] },
  { name: "all three are equal", v: [3, -3, 1] },
];
const number = (x: number) => (Math.abs(x - Math.round(x)) < 1e-9 ? whole(Math.round(x)) : dec(x, 4));
const T = <i>t</i>;

/** An equation of degree 3 of the reader's own, and the sum of the k-th powers of its solutions. */
export default function OwnSums() {
  const [[a, b, c], set] = useState(GIVEN[0].v);
  const [k, power] = useState(10);
  const s = sums(a, b, c, 12);
  const { x, m, d } = solutions(a, b, c);
  const n = different(a, b, c);
  const root = Math.sqrt(Math.abs(d));
  const others = d < 0 ? [`${m ? number(m) + " " : ""}± ${number(root)} i`.trim().replaceAll(" ", "\u00a0")] : [number(m + root), number(m - root)];
  const pull = (i: number, name: string) => <Scrub value={[a, b, c][i]} min={-3} max={3} px={24} label={name} on={(v) => set([a, b, c].map((o, j) => (j === i ? v : o)))} />;
  return (
    <>
      <p className="forms">
        {T}
        <sup>3</sup> = {pull(0, "The number before t squared")} · {T}
        <sup>2</sup> + {pull(1, "The number before t")} · {T} + {pull(2, "The number alone")}, and the powers with the exponent <Scrub value={k} min={1} max={12} px={18} label="The exponent" on={power} />
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.join() === [a, b, c].join())} on={(i) => set(GIVEN[i].v)} label="An equation to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
        <p>
          The solutions are {number(x)}
          {d < 0 ? " and " : ", "}
          {others.join(" and ")}
          {[x, m, root].some((v) => Math.abs(v - Math.round(v)) > 1e-9) && ", rounded"}. The power of the first is {number(x ** k)}, and those of the other two add up to {number(pair(m, d, k))}.
        </p>
        <p className="big">The sum is {whole(s[k])}.</p>
        <p>
          It is the trace of <i>A</i>
          {k > 1 && <sup>{k}</sup>} for this matrix.{" "}
          {n === 3
            ? "The three solutions are different, so here there is even a basis of eigenvectors."
            : `${n === 2 ? "Two of the solutions are" : "All three solutions are"} equal, and this matrix has no basis of eigenvectors. But it can be brought to a triangle, and that is enough.`}
        </p>
        <p className="named">
          <i>A</i> = <Table of={[[0, 0, whole(c)], [1, 0, whole(b)], [0, 1, whole(a)]]} />
        </p>
        <p className="traces" aria-label="The sums for the exponents from 1 to 12">
          {s.slice(1).map((v, i) => (
            <span key={i} data-on={i + 1 === k || undefined}>
              {whole(v)}
            </span>
          ))}
        </p>
      </div>
    </>
  );
}
