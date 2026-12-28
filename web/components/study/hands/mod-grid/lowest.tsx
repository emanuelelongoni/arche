"use client";

import { useRef, useState, type CSSProperties } from "react";
import { clamp } from "../numbers";
import { Grip } from "../kit";
import { reached, rows, type Vec } from "./lattices";
import { Arrow, Points, pair, plane } from "./parts";

const N = 6;
const P = plane(N, 38);

/** Three generators in the reader's hand, all sums of their multiples, and a basis found row by row. */
export default function Lowest() {
  const [gens, put] = useState<Vec[]>([[4, 6], [2, 4], [-2, 2]]);
  const svg = useRef<SVGSVGElement>(null);
  const all = rows(gens);
  const { flat, low } = all;
  const move = (i: number, v: Vec) => put(gens.map((g, k) => (k === i ? ([clamp(v[0], -N, N), clamp(v[1], -N, N)] as const) : g)));
  const basis: Vec[] = [...(flat ? [[flat, 0] as Vec] : []), ...(low ? [low] : [])];
  const mine = basis.filter((b) => gens.some((g) => Math.abs(g[0]) === Math.abs(b[0]) && g[0] * b[1] === g[1] * b[0] && Math.abs(g[1]) === Math.abs(b[1]))).length;
  return (
    <>
      <p>Drag the three ringed points. They generate all the large dots.</p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${P.full} ${P.full}`} className="art art--square" role="group" aria-label="Three generators, all points that they generate, and a basis">
          <Points n={N} p={P} on={(v) => reached(all, v)} />
          {basis.map((b) => (
            <Arrow key={b.join()} from={P.at([0, 0])} to={P.at(b)} kind="hop-a" />
          ))}
          {gens.map((g, i) => (
            <Grip key={i} svg={svg} x={P.at(g)[0]} y={P.at(g)[1]} now={g[0]} min={-N} max={N} says={pair(g)} kind="b" label={`Generator ${i + 1}`} move={(x, y) => move(i, P.from(x, y))} nudge={(d, up) => move(i, up ? [g[0], g[1] + d] : [g[0] + d, g[1]])} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          <p>{low ? `The second coordinates are the multiples of ${low[1]}. In this row ${pair(low)} is taken.` : "All second coordinates are 0. So only the horizontal axis counts."}</p>
          <p>{flat ? `On the horizontal axis are the multiples of ${pair([flat, 0])}.` : low ? "On the horizontal axis there is only 0." : "All three points are 0."}</p>
          <p className="big">{basis.length === 2 ? `A basis: ${basis.map(pair).join(", ")}` : basis.length ? `A basis of one element: ${pair(basis[0])}` : "The empty set is a basis."}</p>
          <p>
            {basis.length === 2
              ? mine === 2
                ? "This time both are among your generators, up to the sign."
                : mine
                  ? "One of them is among your generators, up to the sign. The other had to be made."
                  : "None of them is among your generators, not even up to the sign."
              : basis.length
                ? "All three points lie on one line through 0. One element is enough."
                : "Pull one of them away."}
          </p>
        </div>
      </div>
    </>
  );
}
