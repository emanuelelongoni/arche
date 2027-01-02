"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { Boxes } from "./boxes";
import { difference, invariant, primesOf, shape, size, solutions } from "./types";
import "./grp-abelian.css";

const GIVEN: { name: string; lists: [number[], number[]] }[] = [
  { name: "144 elements", lists: [[4, 36, 1], [2, 8, 9]] },
  { name: "the same or not?", lists: [[6, 10, 28], [2, 14, 60]] },
  { name: "64 elements", lists: [[2, 32, 1], [4, 4, 4]] },
];
const C = ({ of }: { of: number[] }) => (
  <>
    {of.filter((m) => m > 1).length ? (
      of
        .filter((m) => m > 1)
        .map((m, i) => (
          <span key={i}>
            {i > 0 && " × "}
            <i>C</i>
            <sub>{m}</sub>
          </span>
        ))
    ) : (
      <>
        <i>C</i>
        <sub>1</sub>
      </>
    )}
  </>
);

/** Two products of cyclic groups of the reader's choice, their boxes for each prime, and the first equation that tells them apart. */
export default function TwoLists() {
  const [lists, set] = useState(GIVEN[0].lists);
  const [a, b] = lists;
  const ps = [...new Set([...primesOf(a), ...primesOf(b)])].sort((p, q) => p - q);
  const n = difference(a, b);
  const change = (l: number, i: number, v: number) => set(lists.map((o, j) => (j === l ? o.map((m, k) => (k === i ? v : m)) : o)) as [number[], number[]]);
  const width = 560 / Math.max(3, ps.length);
  const w = Math.min(33, (width - 12) / Math.max(1, ...lists.flatMap((o) => ps.map((p) => shape(o, p)[0] ?? 0))));
  return (
    <>
      <div className="hands__acts">
        <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.lists) === String(lists))} on={(i) => set(GIVEN[i].lists)} label="Lists to begin with" />
      </div>
      <div className="duo">
        <svg viewBox="0 0 600 300" className="art" role="img" aria-label={ps.map((p) => `Prime ${p}: rows ${shape(a, p).join(", ") || "none"} and ${shape(b, p).join(", ") || "none"}`).join(". ")}>
          {ps.map((p, i) => (
            <g key={p} transform={`translate(${30 + i * width} 0)`}>
              <text x={0} y={34} data-start>
                {p}
              </text>
              <Boxes x={0} y={52} shape={shape(a, p)} w={w} h={w} />
              <Boxes x={0} y={182} shape={shape(b, p)} w={w} h={w} />
            </g>
          ))}
          <path d="M20 156H590" className="guide" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          {lists.map((o, l) => (
            <p key={l} className="ab-list">
              {o.map((m, i) => (
                <span key={i}>
                  {i > 0 && " × "}
                  <i>C</i>
                  <sub>
                    <Scrub value={m} min={1} max={60} px={9} label={`Factor ${i + 1} of the ${l ? "second" : "first"} group`} on={(v) => change(l, i, v)} />
                  </sub>
                </span>
              ))}
            </p>
          ))}
          <p className="big">{n === null ? "The same group." : "Two different groups."}</p>
          <p>
            {n === null ? (
              <>
                Every equation <i>x</i>
                <sup>n</sup> = <i>e</i> has as many solutions in the one as in the other. Each group is <C of={invariant(a)} />.
              </>
            ) : (
              <>
                The equation <i>x</i>
                <sup>{n}</sup> = <i>e</i> has {solutions(a, n)} {solutions(a, n) === 1 ? "solution" : "solutions"} in the first group and {solutions(b, n)} in the second.
                {size(a) !== size(b) && ` They have ${size(a)} and ${size(b)} elements.`} Written with orders that divide one another, they are <C of={invariant(a)} /> and <C of={invariant(b)} />.
              </>
            )}
          </p>
        </div>
      </div>
    </>
  );
}
