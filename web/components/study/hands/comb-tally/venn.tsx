"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { Tap, count } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { binom, total, weight } from "./count";
import "./tally.css";

// The parts, by the sets in which they lie: 1 for A, 2 for B, 4 for C.
const PLACE = [[52, 48], [122, 112], [278, 112], [200, 88], [200, 252], [138, 168], [262, 168], [200, 154]];
const IN = (i: number) => (i & 1) + ((i >> 1) & 1) + (i >> 2);
const NAMES = ["none", "only A", "only B", "A and B, not C", "only C", "A and C, not B", "B and C, not A", "all three"];
const START = [4, 3, 2, 2, 5, 1, 2, 3];

/** Three sets that the reader fills, and how often each element is counted after S₀, S₁, S₂, S₃. */
export default function Venn() {
  const [e, set] = useState(START);
  const [r, stop] = useState(1);
  const [d, put] = useState(1);
  const S = upTo(4).map((j) => total(e.map((x, i) => x * binom(IN(i), j))));
  const sums = upTo(4).map((q) => total(S.slice(0, q + 1).map((s, j) => (j % 2 ? -s : s))));
  const err = sums[r] - e[0];
  return (
    <>
      <p>Each part shows its number of elements, and below it how often each of them has been counted. Where do you stop?</p>
      <Choose names={["S₀", "S₁", "S₂", "S₃"].map((s) => `after ${s}`)} at={r} on={stop} label="Where the sum stops" />{" "}
      <Choose names={["put one in", "take one out"]} at={d > 0 ? 0 : 1} on={(i) => put(i ? -1 : 1)} label="What a press does" />
      <div className="duo">
        <svg viewBox="0 0 400 310" className="art art--square rings" role="group" aria-label="Three sets that overlap">
          <rect x={8} y={8} width={384} height={294} rx={10} className="venn__box" />
          {[[152, 122, "A", 58, 176], [248, 122, "B", 342, 176], [200, 204, "C", 292, 270]].map(([x, y, n, a, b]) => (
            <g key={n}>
              <circle cx={x} cy={y} r={88} className="venn__set" />
              <text x={a} y={b} className="small">{n}</text>
            </g>
          ))}
          {PLACE.map(([x, y], i) => (
            <Tap key={i} x={x} y={y} r={25} label={`${NAMES[i]}: ${e[i]}`} on={() => set(e.map((v, j) => (j === i ? Math.max(0, Math.min(20, v + d)) : v)))}>
              <text y={1}>{e[i]}</text>
              <text y={20} className={`small ${weight(IN(i), r) !== (i ? 0 : 1) ? "venn__bad" : ""}`}>{weight(IN(i), r) > 0 ? "+" : ""}{signed(weight(IN(i), r))}</text>
            </Tap>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {S.slice(0, r + 1).map((s, j) => (j ? (j % 2 ? ` − ${s}` : ` + ${s}`) : `${s}`)).join("")}
            {r ? ` = ${signed(sums[r])}` : ""}
          </p>
          <p>
            Outside {e[0] === 1 ? "lies one element" : `lie ${e[0]} elements`}. The sum is {err ? `${err > 0 ? "too large" : "too small"} by ${Math.abs(err)}` : "right"}.
          </p>
          <p>
            {r === 3
              ? "Every element in one of the sets is counted 0 times now, and every element outside once."
              : `An element outside is counted once. ${["One in a set should not count, but it does", "One in several sets has been taken away too often", "One in all three sets has been added once too often"][r]}${err ? "" : ", if there is any"}.`}
          </p>
          <p className="lab">{count(total(e), "element")} altogether</p>
        </div>
      </div>
    </>
  );
}
