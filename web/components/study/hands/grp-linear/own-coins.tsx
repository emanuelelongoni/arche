"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { vanishing } from "./small";
import "./linear.css";

const FIRST = [
  [1, 0, 1, 1],
  [0, 1, 1, 0],
  [1, 1, 0, 0],
  [0, 1, 1, 1],
];
const SIZES = [2, 3, 4, 5, 6];
const toss = (n: number) => Array.from({ length: n }, () => Array.from({ length: n }, () => (Math.random() < 0.5 ? 0 : 1)));
const listed = (s: number[]) => (s.length === 1 ? `column ${s[0] + 1}` : `columns ${s.slice(0, -1).map((j) => j + 1).join(", ")} and ${s[s.length - 1] + 1}`);
const RUNS = 300;

/** A square of coins that the reader tosses, or turns one by one. Which sums of columns are zero? */
export default function OwnCoins() {
  const [rows, set] = useState(FIRST);
  const [tally, count] = useState<Record<number, number> | null>(null);
  const n = rows.length;
  const zero = vanishing(rows);
  const first = zero[0];
  const flip = (i: number, j: number) => set(rows.map((r, k) => (k === i ? r.map((x, l) => (l === j ? 1 - x : x)) : r)));
  const many = () => {
    const t: Record<number, number> = {};
    for (let k = 0; k < RUNS; k++) {
      const z = vanishing(toss(n)).length;
      t[z] = (t[z] ?? 0) + 1;
    }
    count(t);
  };
  const again = (m: number) => {
    set(m === FIRST.length ? FIRST : toss(m));
    count(null);
  };
  return (
    <>
      <p>Toss your own square, or turn single coins. We calculate modulo 2.</p>
      <Choose names={SIZES.map((s) => `${s} by ${s}`)} at={SIZES.indexOf(n)} on={(i) => again(SIZES[i])} label="The size of the square" />
      <div className="duo duo--even">
        <div className="coins" role="group" aria-label="The square of coins" style={{ gridTemplateColumns: `repeat(${n}, 44px)` }}>
          {rows.flatMap((r, i) =>
            r.map((x, j) => (
              <button key={`${i}.${j}`} type="button" aria-pressed={x === 1} aria-label={`Row ${i + 1}, column ${j + 1}: ${x}`} onClick={() => flip(i, j)}>
                {x}
              </button>
            )),
          )}
          {rows.map((_, j) => (
            <i key={j} data-on={first?.includes(j) ?? false} aria-hidden />
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">{zero.length ? "This matrix cannot be inverted." : "This matrix can be inverted."}</p>
          <p>
            {!zero.length
              ? `None of the ${2 ** n - 1} sums of columns is zero.`
              : first.length === 1
                ? `${listed(first)[0].toUpperCase()}${listed(first).slice(1)} is zero.`
                : `The ${listed(first)} add up to zero.`}{" "}
            {zero.length > 1 && `In all, ${zero.length} of the ${2 ** n - 1} sums of columns are zero.`}
          </p>
          {tally && (
            <p>
              Among {RUNS} more squares of this size,{" "}
              {Object.keys(tally)
                .map(Number)
                .sort((a, b) => a - b)
                .map((z) => `${tally[z]} had ${z ? z : "no"} vanishing sum${z === 1 ? "" : "s"}`)
                .join(", ")}
              . No other number can occur than {[...Array(n + 1).keys()].map((d) => 2 ** d - 1).join(", ")}.
            </p>
          )}
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(toss(n))}>
          Toss again
        </button>
        <button type="button" className="drill__link" onClick={many}>
          Toss {RUNS} squares and count
        </button>
      </p>
    </>
  );
}
