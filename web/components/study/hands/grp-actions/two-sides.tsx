"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dihedral, elements, generated, mul, order, power, quaternions, upTo } from "../grp-shared/groups";
import "./two-sides.css";

const S3 = dihedral(3, "S₃");
const C6 = generated("six turns", 6, [], upTo(6).map((k): [string, number[]] => [power("t", k), upTo(6).map((i) => (i + k) % 6)]));
const GROUPS = [S3, dihedral(4, "D₄"), quaternions(), C6];
const NAMES = ["S₃", "D₄", "Q₈", "the turns of a hexagon"];

/** A row and a column of a multiplication table, as two permutations of the elements. */
export default function TwoSides() {
  const [{ at, a, b }, put] = useState({ at: 0, a: 1, b: 3 });
  const g = GROUPS[at];
  const n = g.names;
  const all = elements(g);
  const x = all.find((y) => y && y !== a && y !== b) ?? 0;
  const against = all.find((y) => mul(g, a, y) !== mul(g, y, a));
  return (
    <>
      <p>Press the name of a row or of a column, or any place where two of them meet.</p>
      <Choose names={NAMES} at={at} on={(i) => put({ at: i, a: i === 2 ? 2 : 1, b: i === 0 ? 3 : 4 })} label="Which group" />
      <div className="duo">
        <div className="cayley" style={{ "--n": order(g) + 1 } as React.CSSProperties}>
          <span className="sym">·</span>
          {all.map((j) => (
            <button key={j} type="button" aria-label={`Column of ${n[j]}`} data-col={j === b || undefined} onClick={() => put({ at, a, b: j })}>
              {n[j]}
            </button>
          ))}
          {all.map((i) => [
            <button key={i} type="button" aria-label={`Row of ${n[i]}`} data-row={i === a || undefined} onClick={() => put({ at, a: i, b })}>
              {n[i]}
            </button>,
            ...all.map((j) => (
              <button key={`${i},${j}`} type="button" aria-label={`Row of ${n[i]}, column of ${n[j]}`} data-in="" data-row={i === a || undefined} data-col={j === b || undefined} onClick={() => put({ at, a: i, b: j })}>
                {n[mul(g, i, j)]}
              </button>
            )),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            The row of {n[a]} and the column of {n[b]} commute.
          </p>
          <p>
            Take {n[x]}. By the row first: {n[x]} → {n[mul(g, a, x)]} → {n[mul(g, a, x, b)]}. By the column first: {n[x]} → {n[mul(g, x, b)]} → {n[mul(g, a, x, b)]}.
          </p>
          <p>
            Two rows need not: {n[a]} times {n[b]} is {n[mul(g, a, b)]}, and {n[b]} times {n[a]} is {n[mul(g, b, a)]}. So the rows of {n[a]} and {n[b]} {mul(g, a, b) === mul(g, b, a) ? "commute, because these two elements do" : "do not commute"}.
          </p>
          <p>
            {against === undefined
              ? `${n[a]} commutes with every element. So its row is the same permutation as its column.`
              : `The row of ${n[a]} is no column at all. It would have to be the column of ${n[a]}, by what it does to ${n[0]}, but it sends ${n[against]} to ${n[mul(g, a, against)]}, and the column sends it to ${n[mul(g, against, a)]}.`}
          </p>
        </div>
      </div>
    </>
  );
}
