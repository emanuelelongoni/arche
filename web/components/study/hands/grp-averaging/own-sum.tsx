"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { blocks } from "./sums";
import "./averaging.css";

const NAMES = ["1", "(1 2 3)", "(1 3 2)", "(1 2)", "(1 3)", "(2 3)"];
const GIVEN = [
  { name: "(1 2 3) alone", a: [0, 1, 0, 0, 0, 0] },
  { name: "one", a: [1, 0, 0, 0, 0, 0] },
  { name: "all", a: [1, 1, 1, 1, 1, 1] },
  { name: "with signs", a: [1, 1, 1, -1, -1, -1] },
  { name: "without exchanges", a: [2, -1, -1, 0, 0, 0] },
];

/** A sum of the six permutations of three things, and what it does on the three pieces. */
export default function OwnSum() {
  const [a, set] = useState(GIVEN[0].a);
  const { one, other, big } = blocks(a);
  const add = (i: number, d: number) => set(a.map((x, j) => (i === j ? Math.max(-9, Math.min(9, x + d)) : x)));
  const cells = [one, 0, 0, 0, 0, other, 0, 0, 0, 0, big[0], big[1], 0, 0, big[2], big[3]];
  const inside = [0, 5, 10, 11, 14, 15];
  const left = big.filter((x) => x).length;
  const tell = !one && !other && left === 1 ? "Only one entry is left. You have solved it." : !one && !other && left ? "Only the large block is left." : !left && Boolean(one) !== Boolean(other) ? "Only one small block is left." : "Six numbers in front, six numbers in the blocks.";
  return (
    <>
      <p>Put numbers in front of the six permutations. Can you make only one entry of the large block different from zero, and all other five zero?</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.a) === String(a))} on={(i) => set(GIVEN[i].a)} label="Sums to begin with" />
      <div className="duo duo--even">
        <div className="terms" role="group" aria-label="The numbers in front">
          {NAMES.map((n, i) => (
            <div key={n}>
              <p>{n}</p>
              <span>
                <button type="button" aria-label={`Less of ${n}`} onClick={() => add(i, -1)}>
                  −
                </button>
                <output aria-label={`Number in front of ${n}`}>{signed(a[i])}</output>
                <button type="button" aria-label={`More of ${n}`} onClick={() => add(i, 1)}>
                  +
                </button>
              </span>
            </div>
          ))}
        </div>
        <div>
          <div className="big-blocks" role="img" aria-label={`The blocks: ${one}; ${other}; ${big.join(", ")}`}>
            {cells.map((x, i) => (inside.includes(i) ? <div key={i} data-zero={x ? "no" : "yes"}>{signed(x)}</div> : <span key={i} />))}
          </div>
          <div className="duo__say" aria-live="polite">
            <p className="big">{tell}</p>
          </div>
        </div>
      </div>
    </>
  );
}
